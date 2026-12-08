//! [`ShellHost`], the shell's own [`Host`].

use clazel_js::Host;

/// The shell's answers to what ECMA-262 leaves to the host.
///
/// Every hook but `random_u64` keeps the API's stated default: jobs go to
/// the engine's own queue (run by `Runtime::run_jobs`), the clock is the
/// system's and the time zone is UTC. `random_u64` is a fixed-seed
/// xorshift, so a run is repeatable. The host also keeps what the shell's
/// `print` printed, which the Test262 runner reads for `async` tests
/// (`doneprintHandle.js` prints `Test262:AsyncTestComplete`).
#[derive(Debug)]
pub struct ShellHost {
    state: u64,
    printed: String,
}

impl ShellHost {
    /// A host with nothing printed and the generator at its seed.
    pub fn new() -> ShellHost {
        ShellHost {
            state: 0x9E37_79B9_7F4A_7C15,
            printed: String::new(),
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
}
