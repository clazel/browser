//! The embedder's promises: `Scope::new_promise`, `resolve_promise`,
//! `reject_promise`, `promise_resolve`, `promise_then` and `promise_state`.

use clazel_js::{
    Config, DefaultHost, Error, Key, Limits, PromiseState, Realm, RealmOptions, Result, Runtime,
    Source,
};

type Test = core::result::Result<(), Error>;

fn runtime() -> Result<(Runtime, Realm)> {
    let mut rt = Runtime::new(Config::new(Limits::unlimited()), DefaultHost::new())?;
    let realm = rt.scope(|scope| scope.create_realm(RealmOptions::default()))?;
    Ok((rt, realm))
}

fn run(rt: &mut Runtime, realm: &Realm, text: &str) -> Result<()> {
    rt.scope(|scope| {
        let script = scope.compile_script(realm, Source::new("t.js", text))?;
        scope.run_script(&script).map(|_| ())
    })
}

#[test]
fn made_settled_and_followed_by_the_embedder() -> Test {
    let (mut rt, realm) = runtime()?;
    let resolvers = rt.scope(|scope| {
        let (promise, resolvers) = scope.new_promise()?;
        assert!(matches!(
            scope.promise_state(promise)?,
            PromiseState::Pending
        ));
        let global = scope.global(&realm)?;
        scope.set(global, Key::from("p"), promise)?;
        let derived = scope.promise_then(promise, None, None)?;
        scope.set(global, Key::from("q"), derived)?;
        Ok(resolvers)
    })?;
    run(
        &mut rt,
        &realm,
        "var seen = 0; p.then(function (v) { seen = v; });",
    )?;
    rt.scope(|scope| {
        let seven = scope.number(7.0);
        scope.resolve_promise(&resolvers, seven)?;
        // Settling twice is a no-op.
        let eight = scope.number(8.0);
        scope.reject_promise(&resolvers, eight)
    })?;
    rt.run_jobs()?;
    rt.scope(|scope| {
        let global = scope.global(&realm)?;
        let seen = scope.get(global, Key::from("seen"))?;
        assert_eq!(scope.as_number(seen), Some(7.0));
        let q = scope.get(global, Key::from("q"))?;
        match scope.promise_state(q)? {
            PromiseState::Fulfilled(v) => assert_eq!(scope.as_number(v), Some(7.0)),
            _ => return Err(Error::WrongType("a fulfilled promise")),
        }
        let one = scope.number(1.0);
        let r = scope.promise_resolve(one)?;
        assert!(matches!(
            scope.promise_state(r)?,
            PromiseState::Fulfilled(_)
        ));
        // Not a promise.
        let o = scope.new_object()?;
        assert!(scope.promise_state(o).is_err());
        assert!(scope.promise_then(o, None, None).is_err());
        Ok(())
    })
}

#[test]
fn rejected_by_the_embedder() -> Test {
    let (mut rt, _realm) = runtime()?;
    rt.scope(|scope| {
        let (promise, resolvers) = scope.new_promise()?;
        let reason = scope.string("no");
        scope.reject_promise(&resolvers, reason)?;
        match scope.promise_state(promise)? {
            PromiseState::Rejected(v) => {
                assert_eq!(scope.string_to_string_lossy(v)?, "no");
                Ok(())
            }
            _ => Err(Error::WrongType("a rejected promise")),
        }
    })
}
