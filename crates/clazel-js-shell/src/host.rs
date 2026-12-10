//! [`ShellHost`], the shell's own [`Host`].

use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};

use clazel_js::{
    Error, ErrorKind, Exception, Host, LoadPayload, Module, ModuleRequest, Realm, Referrer, Result,
    Scope, Source,
};

/// The shell's answers to what ECMA-262 leaves to the host.
///
/// Every hook but `random_u64` and `load_imported_module` keeps the API's
/// stated default: jobs go to the engine's own queue (run by
/// `Runtime::run_jobs`), the clock is the system's and the time zone is UTC.
/// `random_u64` is a fixed-seed xorshift, so a run is repeatable. The host
/// also keeps what the shell's `print` printed, which the Test262 runner
/// reads for `async` tests (`doneprintHandle.js` prints
/// `Test262:AsyncTestComplete`).
///
/// Modules come from files: once [`ShellHost::load_files`] has named the
/// file being run, `HostLoadImportedModule` reads the file a specifier names,
/// relative to the importing module's file (or to the file being run, for a
/// script or a realm), as Test262's `INTERPRETING.md` says, and keeps one
/// module per file. Before that, every import fails with a `TypeError`.
#[derive(Debug)]
pub struct ShellHost {
    state: u64,
    printed: String,
    files: Option<Files>,
}

/// The module files of one run.
#[derive(Debug)]
struct Files {
    /// The file being run: the base of a script's `import()`.
    main: PathBuf,
    /// The realm imported modules are parsed in.
    realm: Realm,
    /// One module per file.
    by_path: HashMap<PathBuf, Module>,
}

impl ShellHost {
    /// A host with nothing printed and the generator at its seed.
    pub fn new() -> ShellHost {
        ShellHost {
            state: 0x9E37_79B9_7F4A_7C15,
            printed: String::new(),
            files: None,
        }
    }

    /// Appends `line` and a newline to what was printed.
    pub fn print(&mut self, line: &str) {
        self.printed.push_str(line);
        self.printed.push('\n');
    }

    /// Everything printed so far.
    pub fn printed(&self) -> &str {
        &self.printed
    }

    /// Loads modules from files from now on, relative to `main` (the file
    /// being run), parsing them in `realm`. Forgets the modules of an
    /// earlier call.
    pub fn load_files(&mut self, main: &Path, realm: &Realm) {
        self.files = Some(Files {
            main: normal(main),
            realm: realm.clone(),
            by_path: HashMap::new(),
        });
    }

    /// Records that `module` is the module of file `path`, so an import of
    /// that file gives it rather than parsing the file again. Does nothing
    /// before [`ShellHost::load_files`].
    pub fn file_module(&mut self, path: &Path, module: &Module) {
        if let Some(files) = &mut self.files {
            files.by_path.insert(normal(path), module.clone());
        }
    }
}

/// `path` with `.` and `..` resolved, so one file has one name.
pub fn normal(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::ParentDir => {
                out.pop();
            }
            Component::CurDir => {}
            other => out.push(other),
        }
    }
    out
}

/// The host data of the module of file `path` (give it to
/// [`Source::with_host_defined`]): the path, which imports in the module are
/// resolved against.
pub fn file_data(path: &Path) -> Box<dyn core::any::Any + Send> {
    Box::new(normal(path))
}

/// ParseModule of the file `path` in `realm`, carrying its path. `Ok(Err)`
/// is the exception to finish the load with: no such file, or a
/// `SyntaxError`.
fn parse_file(
    scope: &mut Scope<'_>,
    realm: &Realm,
    path: &Path,
) -> Result<core::result::Result<Module, Exception>> {
    let Ok(text) = std::fs::read_to_string(path) else {
        return Ok(Err(
            scope.new_exception(ErrorKind::TypeError, "no such module file")?
        ));
    };
    let name = path.display().to_string();
    let source = Source::new(&name, &text).with_host_defined(file_data(path));
    match scope.parse_module(realm, source) {
        Ok(module) => Ok(Ok(module)),
        Err(Error::Thrown(exception)) => Ok(Err(exception)),
        Err(other) => Err(other),
    }
}

impl Default for ShellHost {
    fn default() -> ShellHost {
        ShellHost::new()
    }
}

impl Host for ShellHost {
    fn random_u64(&mut self) -> u64 {
        // xorshift64 (Marsaglia 2003): never zero from a non-zero seed.
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    /// `HostLoadImportedModule`: finishes at once, with the module of the
    /// file the specifier names.
    fn load_imported_module(
        &mut self,
        scope: &mut Scope<'_>,
        referrer: Referrer<'_>,
        request: &ModuleRequest,
        payload: LoadPayload,
    ) -> Result<()> {
        let Some(files) = &mut self.files else {
            let error = scope.new_exception(ErrorKind::TypeError, "no file is being run")?;
            return scope.finish_loading_imported_module(payload, Err(error));
        };
        let base = match referrer {
            Referrer::Module(_) => scope
                .host_defined(referrer)?
                .and_then(|data| data.downcast_ref::<PathBuf>())
                .cloned()
                .unwrap_or_else(|| files.main.clone()),
            Referrer::Script(_) | Referrer::Realm(_) => files.main.clone(),
        };
        let path = normal(&base.parent().unwrap_or(&base).join(&request.specifier));
        let result = match files.by_path.get(&path) {
            Some(module) => Ok(module.clone()),
            None => {
                let parsed = parse_file(scope, &files.realm, &path)?;
                if let Ok(module) = &parsed {
                    files.by_path.insert(path, module.clone());
                }
                parsed
            }
        };
        scope.finish_loading_imported_module(payload, result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn print_appends_lines_and_random_moves() {
        let mut h = ShellHost::new();
        h.print("a");
        h.print("b");
        assert_eq!(h.printed(), "a\nb\n");
        let (x, y) = (h.random_u64(), h.random_u64());
        assert_ne!(x, y);
        assert_ne!(x, 0);
    }

    #[test]
    fn normal_resolves_dots() {
        assert_eq!(
            normal(Path::new("/a/b/./c/../d.js")),
            PathBuf::from("/a/b/d.js")
        );
    }
}
