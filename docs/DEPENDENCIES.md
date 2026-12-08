# Dependencies

Every third-party package in the resolved dependency graph (`Cargo.lock`)
needs a row in the allowlist below (see CLAUDE.md rule 8). `cargo xtask check`
enforces it:

1. Every resolved third-party package has a row with its **exact** version,
   and comes from crates.io. Git and path dependencies outside the workspace
   are rejected.
2. Every row is used. Stale rows fail, so the table never lists more than
   is really there.
3. The class matches how the package is reached:
   - `shipped`: may be reached directly from browser crates (every
     workspace crate except tooling). Allowed only for crypto (verified
     libraries), OS and windowing bindings, and GPU access.
   - `proof`: reached from browser crates only through `vstd`, or below a
     dev-only edge. This is Verus's proof library and its macro chain; ghost
     code is erased from normal builds. (A proof package may also be reached
     below a dev-only edge, as `proc-macro2` is through `serde_derive` named
     by `time` under the always-false `cfg(any())`: neither is compiled into a
     shipped binary.)
   - `test`: reached from browser crates only through their
     `[dev-dependencies]`, so it is compiled into test binaries and never
     into the browser. Used for differential testing against other engines.
     The checker follows the edge kind in `cargo metadata`: a package that a
     browser crate also reaches through `[dependencies]` or
     `[build-dependencies]` fails, whatever its row says.
   - `tooling`: must be unreachable from browser crates. Used by `xtask`,
     which never ships.

A package used in more than one way takes the strictest class that covers
all of them, in the order `shipped`, `proof`, `test`, `tooling` (e.g. one
used by both proof and tooling code is `proof`).

Dev-dependencies of browser crates are pinned to an exact version
(`=x.y.z`) like everything else.

Changing a row is a reviewable act. Adding one means saying why below.

<!-- BEGIN ALLOWLIST: checked by `cargo xtask check` -->
| Package | Version | Class | Why |
|---------|---------|-------|-----|
| vstd | 0.0.0-2026-10-04-0306 | proof | Verus standard library (`Seq`, `spec fn`s). Pinned to the installed Verus release. |
| verus_builtin | 0.0.0-2026-09-16-0054 | proof | Verus built-in items, required by `vstd`. |
| verus_builtin_macros | 0.0.0-2026-09-20-0158 | proof | The `verus!` macro (proc-macro). |
| verus_state_machines_macros | 0.0.0-2026-09-06-0133 | proof | Verus state-machine macros (proc-macro), required by `vstd`. |
| verus_syn | 0.0.0-2026-09-06-0133 | proof | Verus's fork of `syn`, used by its macros. |
| verus_prettyplease | 0.0.0-2026-09-06-0133 | proof | Verus macro output formatting. |
| syn | 2.0.119 | shipped | Rust parser, used by Verus's macros. Also compiled into the browser for libcrux (`clazel-crypto`), as part of `libcrux-macros`'s proc-macro chain, which runs at compile time only. |
| synstructure | 0.13.2 | proof | Derive helper, used by Verus's macros. |
| convert_case | 0.4.0 | proof | Identifier case conversion, used by Verus's macros. |
| indexmap | 2.14.2 | proof | Ordered map, used by Verus's macros. |
| hashbrown | 0.17.1 | proof | Hash table, used by `indexmap`. |
| equivalent | 1.0.3 | proof | Key comparison trait, used by `indexmap`. |
| proc-macro2 | 1.0.107 | shipped | Token streams for Verus's macros. Also used by `xtask` (with `span-locations`) to lex source files. Also compiled into the browser for libcrux (`clazel-crypto`), as part of `libcrux-macros`'s proc-macro chain, which runs at compile time only. |
| quote | 1.0.47 | shipped | Token generation for Verus's macros. Also locked under `serde_derive` (tooling). Also compiled into the browser for libcrux (`clazel-crypto`), as part of `libcrux-macros`'s proc-macro chain, which runs at compile time only. |
| unicode-ident | 1.0.27 | shipped | Identifier rules for `proc-macro2`. Also compiled into the browser for libcrux (`clazel-crypto`), as part of `libcrux-macros`'s proc-macro chain, which runs at compile time only. |
| encoding_rs | 0.8.35 | test | Firefox's Encoding Standard implementation: the reference engine in `clazel-encoding`'s differential tests (`tests/conformance_utf8.rs`, `tests/conformance_legacy.rs`: labels, the legacy decoders and the single-byte encoder) and for the labels `clazel-html`'s sniffer resolves (`tests/conformance_sniff.rs`). Pinned to 0.8.35, whose only dependency is `cfg-if`; later releases add five more. |
| base64 | 0.22.1 | test | RFC 4648 base64 implementation (rust-base64): the reference engine in `clazel-base64`'s differential test (`tests/conformance_base64.rs`). No dependencies. |
| mime | 0.3.17 | test | hyperium's media type parser (used by `hyper` and `reqwest`): the reference engine in `clazel-mime`'s differential test (`tests/conformance_mime_types.rs`). No dependencies. |
| infer | 0.19.0 | test | A file-type detector by magic numbers (bojand/infer), written without the WHATWG standard: the reference in `clazel-mime`'s sniffing differential test (`tests/conformance_sniffing.rs`). Used without default features, so it has no dependencies (`cfb` is optional). |
| psl-types | 2.0.11 | test | Types of the `publicsuffix` crate's API (no dependencies). |
| publicsuffix | 2.3.0 | test | An independent Public Suffix List implementation (rust-publicsuffix, used by `cookie_store`), written from the list's own format: the reference engine in `clazel-psl`'s differential test (`tests/conformance_differential.rs`). Used without default features, so it has no `idna` dependency and handles ASCII hosts only; its only dependency is `psl-types`. |
| cssparser | 0.38.0 | test | Servo's CSS Syntax parser: the reference engine in `clazel-css`'s differential test (`tests/conformance_differential.rs`, phase-5.md item 5.4). It adds the seven packages in the rows below. |
| cssparser-macros | 0.7.1 | test | Procedural macros of `cssparser` (`match_byte!`). |
| dtoa | 1.0.11 | test | Float formatting, required by `dtoa-short`. No dependencies. |
| dtoa-short | 0.3.5 | test | Short float formatting, required by `cssparser`. |
| phf | 0.14.0 | test | Perfect-hash static maps, required by `cssparser`. A newer major version than the `phf` that `web_atoms` needs. |
| phf_generator | 0.14.0 | test | The perfect-hash search used by `phf_macros`. |
| phf_macros | 0.14.0 | test | The `phf_map!` macro, enabled by `cssparser`. |
| phf_shared | 0.14.0 | test | The hashing shared by `phf` and its generator. |
| selectors | 0.36.1 | test | Servo's selector engine (parsing, matching, specificity, serialization): the reference engine in `clazel-selectors`'s differential test (`tests/conformance_differential.rs`, phase-5.md item 5.5). It adds the nine packages in the rows below, and uses `cssparser` 0.36.0 (not the 0.38.0 `clazel-css` uses) because it requires that version. |
| cssparser | 0.36.0 | test | The CSS Syntax parser `selectors` 0.36.1 is written against, for its tokenizer and `ToCss`. |
| cssparser-macros | 0.6.1 | test | Procedural macros of `cssparser` 0.36.0. |
| derive_more | 2.1.1 | test | Derive macros for `Add`, required by `selectors` (specificity arithmetic). |
| derive_more-impl | 2.1.1 | test | The procedural macros of `derive_more`. |
| phf_macros | 0.13.1 | test | The `phf_map!` macro of the `phf` 0.13 line, enabled by `cssparser` 0.36.0. |
| rustc_version | 0.4.1 | test | Compiler version detection in the build script of `derive_more-impl`. |
| semver | 1.0.28 | test | Version parsing, required by `rustc_version`. |
| servo_arc | 0.4.3 | test | Servo's `Arc`, in `selectors`'s selector representation. |
| stable_deref_trait | 1.2.1 | test | The `StableDeref` marker trait, required by `servo_arc`. |
| cfg-if | 1.0.5 | shipped | `#[cfg]` helper macro, required by `encoding_rs`. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| percent-encoding | 2.3.2 | test | rust-url's percent-encoding (used by the `url` crate and Servo): a reference engine in `clazel-percent`'s differential test (`tests/conformance_percent.rs`). No dependencies. |
| form_urlencoded | 1.2.2 | test | rust-url's `application/x-www-form-urlencoded` serializer: the reference for that percent-encode set in the same test. Its only dependency is `percent-encoding`. |
| url | 2.5.8 | test | rust-url, the WHATWG URL parser used by Servo: the reference engine in `clazel-url`'s differential test (`tests/conformance_url.rs`); also a dev-dependency of `clazel-kernel`, whose differential test parses the URLs of its generated traces with it. Used without default features, so its `std` feature (which names `serde` as a weak dependency) is off; its dependencies (`form_urlencoded`, `idna`, `percent-encoding`) are already listed. |
| idna | 1.1.0 | test | rust-url's IDNA implementation (used by the `url` crate, Servo and Firefox): the reference engine in `clazel-idna`'s Punycode and UTS #46 differential tests (`tests/conformance_punycode.rs`, `tests/conformance_uts46.rs`). |
| idna_adapter | 1.1.0 | test | `idna`'s Unicode back end, pinned to 1.1.0, the unicode-rs one (the 1.2 releases pull in ICU4X, about twenty crates). |
| idna_mapping | 1.1.0 | test | UTS #46 mapping data for `idna_adapter` 1.1.0. |
| unicode-joining-type | 1.0.0 | test | Joining_Type data, required by `idna_mapping`. No dependencies. |
| unicode-bidi | 0.3.18 | test | Bidi_Class data, required by `idna_adapter` 1.1.0. |
| unicode-normalization | 0.1.26 | test | NFC, required by `idna_adapter` 1.1.0. |
| tinyvec | 1.13.3 | test | Small-vector type, required by `unicode-normalization`. |
| smallvec | 1.16.3 | test | Small-vector type, required by `idna`. No dependencies. |
| utf8_iter | 1.0.4 | test | UTF-8 iteration, required by `idna`. No dependencies. |
| cookie_store | 0.21.1 | test | The cookie jar of reqwest's `cookie_store` feature (it follows RFC 6265): the reference engine in `clazel-cookie`'s differential test (`tests/conformance_differential.rs`) and in `clazel-kernel`'s (multi-renderer `document.cookie` traces). Used without default features, so it has no Public Suffix List and no serde. Pinned to 0.21.1, whose `time` requirement (^0.3.16) lets `time` stay at 0.3.17, which has no dependency on `deranged`, `powerfmt` or `num-conv`. |
| cookie | 0.18.2 | test | The `cookie` crate (`Cookie::parse`), used by `cookie_store`. Its dependencies are `time`, `percent-encoding` (already listed) and, as a build dependency, `version_check`. |
| time | 0.3.17 | test | Date and time types, required by `cookie` and `cookie_store`; also a direct dev-dependency of `clazel-cookie` and `clazel-kernel`, to pin it to 0.3.17 (later releases pull `deranged`, `powerfmt` and `num-conv`). Its optional `serde` dependency is named by the weak feature `serde?/alloc`, which `cargo metadata` lists as an edge although `cargo tree` shows none; that is why `serde` and its pinned dependencies are `test` and not `tooling`. |
| time-core | 0.1.0 | test | `time`'s shared constants. No dependencies. |
| time-macros | 0.2.6 | test | `time`'s `format_description!` and date macros (proc-macro), required by `time` with the `macros` feature that `cookie` asks for. Its only dependency is `time-core`. |
| version_check | 0.9.5 | test | Rust version detection in `cookie`'s build script. No dependencies. |
| document-features | 0.2.12 | test | Documentation generation helper (proc-macro) named by `cookie_store`. Its only dependency is `litrs`. |
| litrs | 1.0.1 | test | Literal parsing, required by `document-features`. No dependencies (its `proc-macro2` feature is off). |
| log | 0.4.34 | shipped | The `log` facade, required by `cookie_store`. No dependencies. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| libc | 0.2.190 | shipped | Rust bindings to the C library: struct layouts and constants (`sock_filter`, `sock_fprog`, `CLONE_NEW*`, `SECCOMP_SET_MODE_FILTER`, `SYS_seccomp`, `SYS_landlock_*`, `SYS_ptrace`, `PTRACE_ATTACH`, `PR_SET_NO_NEW_PRIVS`) and the declarations of `prctl`, `syscall`, `unshare`, `fork`, `_exit` and `getrandom`, for `clazel-sys` only (CLAUDE.md rules 1 and 8). Reached only on Linux (`[target.'cfg(target_os = "linux")'.dependencies]`), with default features off, so it has no dependencies; macOS needs none. Getting these layouts wrong by hand is undefined behaviour, which is why it is a dependency rather than our own declarations. It is also reached by `cpufeatures` (class `test`, below the dev-only edge of `sha2` in `clazel-pkcs1`), on every target; that edge compiles into test binaries only. It is also reached by `libcrux-platform` (CPU feature detection for the never-called `libcrux-sha3`, below `clazel-crypto`), on the targets where that crate names it. |
| minicbor | 2.3.1 | test | A small CBOR codec (no_std): the reference engine in `clazel-ipc`'s differential test (`tests/conformance_cbor.rs`). Chosen over `ciborium` (which pulls `serde`, `half` and two more). Used without default features (only `alloc`), so it has no dependencies. It accepts non-shortest arguments, which the test accounts for. |
| html5gum | 0.8.4 | test | A WHATWG HTML tokenizer written from the standard by an independent author: the reference engine in `clazel-html`'s differential test (`tests/conformance_tokenizer.rs`), on the html5lib inputs and on random and mutated inputs. Used without default features (they add only `jetscii`, a SIMD search helper), so it has no dependencies. Pinned to 0.8.4 (June 2026); 0.9.0 was a day old when this row was added. It predates the standard's processing instruction states, which the test accounts for. Chosen over `html5ever`'s tokenizer, which pulls `markup5ever`, `string_cache`, `tendril`, `phf` and their chains. |
| simple-dns | 0.12.0 | test | A DNS message parser and writer (balliegojr/simple-dns): the reference engine in `clazel-dns`'s differential test (`tests/conformance_dns.rs`), which writes random messages with it (with and without name compression), reads them with `clazel-dns` and compares, and compares what both read from the same mutated octets. Chosen as the full-message parser with the fewest dependencies that also writes responses: `dnsparse` has none but reads only the header, questions and answers (and uses `unsafe`), and `dns-parser` has two (`byteorder`, `quick-error`) and writes only queries. Its only dependency is `bitflags`. |
| httparse | 1.10.1 | test | The HTTP/1.x message-head parser of hyper (Sean McArthur's `httparse`): the reference engine in `clazel-http`'s differential test (`tests/conformance_http.rs`), which compares the status code, every field and the head length it reads from random and mutated responses with ours. It parses only the head, so the framing (`Content-Length`, chunked) is checked against expectations the test builds by construction. Used without default features (`std` adds nothing to it); no dependencies, and its build script uses none. |
| bitflags | 2.13.2 | shipped | Bit-flag macro, required by `simple-dns`. No dependencies. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| sha2 | 0.10.9 | test | RustCrypto's SHA-2: computes SHA-256 for `clazel-tls`'s test-only RFC 5869 reference provider and the message digests in `clazel-pkcs1`'s conformance test (`tests/conformance_pkcs1.rs`) and `clazel-p384`'s differential test (`tests/conformance_differential.rs`), since the verifiers take the digest as input and Wycheproof gives messages. Also computes the digests in the generated ECDSA conformance tables (`xtask/src/testdata/hash.rs`, tooling). Used without default features. Not a differential engine for the verifiers (no RSA or ECDSA in it). Its dependencies: `cfg-if`, `cpufeatures` and `digest`. |
| sha1 | 0.10.6 | tooling | RustCrypto's SHA-1, for `xtask` only: the converter of NIST's CAVP `SigVer.rsp` (`xtask/src/testdata/nist_cavp_sigver.rs`) hashes each message with the hash of its section, and the P-384 sections include SHA-1. Never reached from a browser crate. Used without default features. Its dependencies: `cfg-if`, `cpufeatures` and `digest` (all listed, with a stricter class). |
| digest | 0.10.7 | test | RustCrypto's hash trait, required by `sha2`. Without default features its dependencies are `block-buffer` and `crypto-common`. |
| block-buffer | 0.10.4 | test | Block buffering for `digest`. Its only dependency is `generic-array`. |
| crypto-common | 0.1.7 | test | Common traits of the RustCrypto crates, required by `digest`. Its dependencies are `generic-array` and `typenum`. |
| generic-array | 0.14.7 | test | Fixed-size arrays with type-level lengths, required by `block-buffer` and `crypto-common`. Its dependencies are `typenum` and, as a build dependency, `version_check` (already listed). |
| typenum | 1.20.1 | test | Type-level numbers, required by `generic-array` and `crypto-common`. No dependencies. |
| cpufeatures | 0.2.17 | test | CPU feature detection for `sha2`'s hardware paths. Its only dependency is `libc` (already listed, class `shipped`, which is the stricter class). |
| serde_json | 1.0.154 | shipped | `xtask` parses `cargo metadata` output. Also the reference engine of `clazel-json`'s differential test (`tests/conformance_differential.rs`, a dev-dependency): a JSON parser written from RFC 8259 by other people. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| serde_core | 1.0.229 | shipped | Required by `serde_json`. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| itoa | 1.0.18 | shipped | Integer formatting, required by `serde_json`. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| memchr | 2.8.3 | shipped | Byte search, required by `serde_json`. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| zmij | 1.0.23 | shipped | Float formatting, required by `serde_json`. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| serde | 1.0.229 | shipped | Locked but never compiled: `serde_json` names it under the always-false `cfg(any())` to pin versions. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| serde_derive | 1.0.229 | shipped | Locked but never compiled: `serde_core` names it under `cfg(any())`. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| syn | 3.0.9 | shipped | Locked but never compiled: dependency of `serde_derive`. Also compiled into the browser for libcrux (`clazel-crypto`), as part of `libcrux-macros`'s proc-macro chain, which runs at compile time only. |
| rustls | 0.23.46 | test | A TLS library in Rust: the reference engine in `clazel-tls`'s differential test (`tests/conformance_tls_formats.rs`) and, in `clazel-crypto`'s `tests/conformance_tls.rs`, the TLS 1.3 server that our client handshakes with end to end. `clazel-tls` uses it without default features, so no cryptography provider is built and nothing but the message codec of `rustls::internal::msgs` (read one handshake message, alert or change_cipher_spec; fragment a payload into records; the number enums) is used. `clazel-crypto` (a dev-dependency only) adds the `std` and `ring` features and the test configures the `ring` provider for TLS 1.3, `TLS_CHACHA20_POLY1305_SHA256` and a test X25519 group only (`tls12`, `logging`, `aws-lc-rs` and `read_buf` stay off); the `ring` feature adds no package, because `ring` is already below `clazel-p384`'s differential test (the chosen provider is the one with no new package: `aws-lc-rs` would add `aws-lc-sys`, a C and CMake build). `cargo tree` shows six dependencies under it: `once_cell`, `rustls-pki-types`, `rustls-webpki`, `subtle`, `untrusted` and `zeroize`. rustls forbids `unsafe` (`#![forbid(unsafe_code)]`); `rustls-pki-types` has one `mem::transmute`, and `zeroize`, `once_cell` and `subtle` contain `unsafe`; `rustls-webpki` and `untrusted` have none. `clazel-net` (a dev-dependency only, the same `std` and `ring` features) runs the same server configuration over a loopback TCP socket in `tests/tls.rs`, against its `TlsConnection` and its `Driver`; that adds no package. `clazel` (a dev-dependency only, the same features) runs it in `tests/host.rs` for an `https:` navigation through the host and the kernel; that adds no package either. Test-class code never ships. |
| rustls-pki-types | 1.15.1 | test | rustls's shared types for certificates, keys and names, required by `rustls`, `rustls-webpki` and `webpki-root-certs`, and used directly by `clazel-x509`'s differential test. Its only dependency is `zeroize`. |
| webpki-root-certs | 1.0.11 | test | Mozilla's trusted roots, generated from the CCADB's report: the second record `clazel-x509`'s `tests/conformance_roots.rs` compares the root table with. Data only, CDLA-Permissive-2.0. Its only dependency is `rustls-pki-types`. |
| rustls-webpki | 0.103.16 | test | rustls's certificate verifier, required by `rustls`, and the independent engine of `clazel-x509`'s differential test (`tests/limbo/differential.rs`), which gives it a stand-in that accepts every signature. In `clazel-tls`'s test it is compiled without its `ring` and `aws-lc-rs` features, so it has no cryptography, and none of its code runs there (only the message codec does). In `clazel-crypto`'s end-to-end test the `ring` feature is on (it follows from `rustls/ring`), so rustls's server signing and its own verifier use `ring`; our client never calls it. Its dependencies are `rustls-pki-types`, `untrusted` and, with that feature, `ring`. |
| zeroize | 1.9.1 | test | Zeroing of memory on drop, required by `rustls`, `rustls-pki-types` and `der`'s `alloc` feature. No dependencies as built. |
| subtle | 2.6.1 | test | Constant-time comparison helpers, required by `rustls`. No dependencies. |
| once_cell | 1.21.4 | shipped | Lazily initialised values, required by `rustls`. No dependencies as built. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| untrusted | 0.9.0 | test | A zero-copy reader for untrusted input, required by `ring` (compiled into `clazel-p384`'s test binaries) and by `rustls-webpki`. No dependencies. |
| ring | 0.17.14 | test | The independent engine of `clazel-p384`'s differential test (`tests/conformance_differential.rs`, a dev-dependency with default features off and `alloc` on): `ECDSA_P384_SHA384_FIXED_SIGNING` signs random messages with generated P-384 keys, and `ECDSA_P384_SHA384_FIXED` verifies the same signatures and damaged copies of them, so every verdict of `clazel_p384::verify::verify` is compared with a BoringSSL-derived implementation that shares no code with ours. C and assembly, compiled by `cc`, so the test is ignored under Miri. Compiled into test binaries only. Also the cryptography provider (`rustls/ring`, with `ring`'s default features `alloc` and `dev_urandom_fallback`, which add no package) of the TLS 1.3 server in `clazel-crypto`'s `tests/conformance_tls.rs`: it signs the server's CertificateVerify (ECDSA P-256, RSA-PSS), runs its ChaCha20-Poly1305 and its random numbers; the test is `#![cfg(not(miri))]`. The same provider serves `clazel-net`'s `tests/tls.rs` (through `rustls/ring`; `clazel-net` does not name `ring` itself), also `#![cfg(not(miri))]`. Also named by `rustls-webpki`'s `ring` dependency (`ring?/alloc` in weak features, and now a real one through `rustls/ring`). |
| cc | 1.10.0 | shipped | Build dependency of `ring`: it compiles `ring`'s C and assembly, so it runs when `clazel-p384`'s tests are built (never for the browser; `ring` is a dev-dependency). Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| find-msvc-tools | 0.1.15 | shipped | Dependency of `cc`, compiled with it when `ring` is built for `clazel-p384`'s tests (it only does anything on Windows). Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| shlex | 2.0.1 | shipped | Dependency of `cc`, compiled with it when `ring` is built for `clazel-p384`'s tests. Also reached from libcrux (`clazel-crypto`) through normal edges under `cfg(hax)` or `cfg(valgrind_ct_test)`, which our builds never set, so it is locked there but never compiled into the browser. |
| getrandom | 0.2.17 | test | Dependency of `ring` (its `SystemRandom`, which draws the differential test's keys and signing nonces from the operating system). Compiled into `clazel-p384`'s and `clazel-crypto`'s test binaries; on macOS `ring` does not call it. |
| wasi | 0.11.1+wasi-snapshot-preview1 | test | Locked but never compiled: `getrandom`'s WASI target dependency. |
| windows-sys | 0.52.0 | test | Locked but never compiled: `ring`'s and `getrandom`'s Windows target dependency. |
| windows-targets | 0.52.6 | test | Locked but never compiled: dependency of `windows-sys`. |
| windows_aarch64_gnullvm | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| windows_aarch64_msvc | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| windows_i686_gnu | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| windows_i686_gnullvm | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| windows_i686_msvc | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| windows_x86_64_gnu | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| windows_x86_64_gnullvm | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| windows_x86_64_msvc | 0.52.6 | test | Locked but never compiled: Windows import library, dependency of `windows-targets`. |
| der | 0.8.2 | test | RustCrypto's DER implementation (used by `rsa`, `x509-cert` and `pkcs8`): the reference engine in `clazel-der`'s differential test (`tests/conformance_der.rs`). Also `clazel-store`'s `tests/conformance_store.rs`, with the same features, which decodes the store's headers and records with it. Used with default features off and only `alloc` and `oid`, so its only dependencies are `const-oid` and `zeroize` (the smallest DER crate that parses and writes every type item 3.5a covers; no other candidate was needed). Pinned to 0.8.2, the latest stable release. |
| const-oid | 0.10.2 | test | `der`'s OBJECT IDENTIFIER type (the `oid` feature). No dependencies with default features off. |
| crc | 3.4.0 | test | A generic CRC library (crc-rs), `#![forbid(unsafe_code)]`: the independent engine for CRC-32C in `clazel-store`'s `tests/conformance_store.rs`, from its catalogue entry `CRC_32_ISCSI`. Its only dependency is `crc-catalog`.
| crc-catalog | 2.5.0 | test | The parameters of known CRCs (Greg Cook's catalogue), used by `crc`. No dependencies.
| html5ever | 0.39.0 | test | Servo's HTML parser (tokenizer and tree builder, written from the WHATWG standard by an independent team): the second engine in `clazel-treebuilder`'s differential test (`tests/conformance_html5ever.rs`) and, as the type provider for `markup5ever_rcdom`, a dev-dependency of `clazel-dom` (`tests/conformance_dom.rs`), on the WPT tree-construction inputs and on random tag soup (Phase 4 items 4.0 and 4.11). Pinned to 0.39.0, the newest release `markup5ever_rcdom` (its only published tree) supports; 0.40.1 has no matching `markup5ever_rcdom`. Its dependencies are `log` (already listed) and `markup5ever`. These 22 rows (`html5ever` to `windows-link`) are the whole cost of the oracle; the alternative in 4.11, a pinned binary built outside the workspace, was not needed. |
| markup5ever_rcdom | 0.39.0+unofficial | test | The reference-counted DOM that `html5ever`'s own tests build (its `TreeSink`), published by the Servo project as "unofficial": the tree the differential prints in the suite's format. Also the independent engine of `clazel-dom`'s differential (`tests/conformance_dom.rs`), which applies random tree operations to it and to the arena. It depends on `html5ever`, `markup5ever` (with its `serde` feature), `tendril` and `xml5ever`. |
| markup5ever | 0.39.0 | test | The interfaces shared by `html5ever` and `xml5ever` (`TreeSink`, `QualName`, atoms). Its dependencies are `log`, `tendril` and `web_atoms`. |
| xml5ever | 0.39.0 | test | Servo's XML parser, required by `markup5ever_rcdom` (which can hold either parser's tree); not called by the test. Its dependencies are `log` and `markup5ever`. |
| web_atoms | 0.2.6 | test | The interned tag, attribute and namespace names of `markup5ever` (static atom tables generated at build time). Its dependencies are `phf` and `string_cache`, and, as build dependencies, `phf_codegen` and `string_cache_codegen`. |
| tendril | 0.5.1 | test | The compact string buffer `html5ever` reads input into and stores text in. Its only dependency (without its optional `encoding_rs`) is `new_debug_unreachable`. |
| new_debug_unreachable | 1.0.6 | test | An `unreachable!` that is checked in debug builds, required by `tendril` and `string_cache`. No dependencies. |
| string_cache | 0.9.0 | test | String interning (atoms), required by `web_atoms`. Its dependencies are `new_debug_unreachable`, `parking_lot`, `phf_shared`, `precomputed-hash` and, through its default `serde_support` feature, `serde` (already listed). |
| string_cache_codegen | 0.6.1 | test | Build-time generator of `string_cache`'s static atom sets, a build dependency of `web_atoms`. Its dependencies are `phf_generator`, `phf_shared`, `proc-macro2` and `quote` (the last two already listed, class `proof`). |
| precomputed-hash | 0.1.1 | test | A trait for types carrying their hash, required by `string_cache`. No dependencies. |
| parking_lot | 0.12.5 | test | Mutex, required by `string_cache` for its dynamic atom set. Its dependencies are `lock_api` and `parking_lot_core`. |
| lock_api | 0.4.14 | test | Lock traits of `parking_lot`. Its only dependency (without optional features) is `scopeguard`. |
| scopeguard | 1.2.0 | test | Run-on-scope-exit helper, required by `lock_api`. No dependencies. |
| parking_lot_core | 0.9.12 | test | `parking_lot`'s thread parking. Its dependencies are `cfg-if`, `libc` and `smallvec` (already listed), `redox_syscall` on Redox and `windows-link` on Windows. |
| redox_syscall | 0.5.18 | test | Redox system calls, required by `parking_lot_core` on Redox only (locked, not compiled on our targets). Its only dependency is `bitflags` (already listed). |
| phf | 0.13.1 | test | Perfect-hash static maps, required by `web_atoms`. Its only dependency (its `macros` and `serde` features are off) is `phf_shared`. |
| phf_shared | 0.13.1 | test | The hashing shared by `phf`, its generator and `string_cache`. Its only dependency is `siphasher`. |
| siphasher | 1.0.4 | test | SipHash, required by `phf_shared`. No dependencies. |
| phf_codegen | 0.13.1 | test | Build-time generator of `phf` maps, a build dependency of `web_atoms`. Its dependencies are `phf_generator` and `phf_shared`. |
| phf_generator | 0.13.1 | test | The perfect-hash search used by `phf_codegen` and `string_cache_codegen` at build time. Its dependencies are `fastrand` and `phf_shared`. |
| fastrand | 2.5.0 | test | A small PRNG, required by `phf_generator` (build time only). No dependencies as used. |
| fiat-crypto | 0.3.0 | shipped | fiat-crypto's Coq-synthesized word-by-word Montgomery arithmetic (`MIT OR Apache-2.0 OR BSD-1-Clause`), mul, add and sub carry Coq proofs of the postconditions printed above them; no `unsafe` anywhere in the crate; no dependencies. Default features off (`std` only lifts `no_std`). P-384's field and scalar arithmetic for `clazel-p384` (`src/axioms.rs`), which `clazel-crypto`'s certificate-chain links call for P-384 issuer keys (design P17), so it is compiled into the browser: exactly six calls, `fiat_p384_{mul,add,sub}` of `p384_64` (mod p) and `fiat_p384_scalar_{mul,add,sub}` of `p384_scalar_64` (mod n), each one axiom. The crate's other generated modules are compiled but never called. Its generated code indexes arrays and uses plain arithmetic, which our lints would reject, so it cannot be vendored (CLAUDE.md rule 2); it is taken as a verified library (rule 8) instead. |
| libcrux-chacha20poly1305 | 0.0.10 | shipped | libcrux, badge `verified-hacl` (safe Rust from proven HACL* code), no `unsafe`. ChaCha20-Poly1305 (RFC 8439): the record AEAD (`traffic::provider::Factory`). Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-curve25519 | 0.0.9 | shipped | libcrux, badge `verified-hacl` (safe Rust from proven HACL* code), no `unsafe`. X25519 (RFC 7748): `hello::key_exchange::KeyExchange`. Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-ecdsa | 0.0.9 | shipped | libcrux, badge `verified-hacl` (safe Rust from proven HACL* code), no `unsafe`. ECDSA P-256 with SHA-256 (FIPS 186-5): `ecdsa_secp256r1_sha256` CertificateVerify signatures; with SHA-256 or SHA-384, `ecdsa-with-SHA256/384` certificate links under a P-256 issuer key. Only `p256::verify` with raw r, s and the point coordinates X and Y is called; its DER signature helpers are not (we parse Ecdsa-Sig-Value with `clazel-der`, CLAUDE.md rule 8). Default features off, so `rand` is not reached. Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-p256 | 0.0.9 | shipped | libcrux, badge `verified-hacl`, no `unsafe`. The P-256 field and point arithmetic and HACL's `ecdsa_verif_p256_sha2`, required by `libcrux-ecdsa`. |
| libcrux-rsa | 0.0.9 | shipped | libcrux, badge `verified-hacl`, no `unsafe`. RSASSA-PSS verification (RFC 8017 §8.1.2) with the public exponent fixed to 65537: `rsa_pss_rsae_sha256/384/512` CertificateVerify signatures. It has no PKCS#1 v1.5, which `clazel-pkcs1` provides. Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-ed25519 | 0.0.10 | shipped | libcrux, badge `verified-hacl`, no `unsafe`. Ed25519 verification (RFC 8032 §5.1.7): `ed25519` CertificateVerify signatures. Its optional `rand_core` and `tls_codec` are not enabled. Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-hacl-rs | 0.0.6 | shipped | Support crate of libcrux: The F*/Low* runtime support every HACL-derived libcrux crate links (bignum, fstar and lowstar shims). Badge `pre-verification`; no compiled `unsafe` (the one `mem::zeroed` in `util/memzero0.rs` is commented out, which also makes its `memzero` a no-op: HACL's zeroisation of temporaries does not happen). |
| libcrux-hkdf | 0.0.9 | shipped | libcrux, badge `verified-hacl` (safe Rust from proven HACL* code), no `unsafe`. HKDF-SHA256 (RFC 5869): `Crypto::extract` and `Crypto::expand`. Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-hmac | 0.0.9 | shipped | libcrux, badge `verified-hacl` (safe Rust from proven HACL* code), no `unsafe`. HMAC-SHA256 (RFC 2104): `Crypto::hmac`. Its non-optional `libcrux-sha3` dependency is for HMAC-SHA3 types we never use (see `libcrux-sha3`). Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-intrinsics | 0.0.9 | shipped | Support crate of libcrux: Compiled but never called: SIMD intrinsics for `libcrux-sha3`. Badge `pre-verification`; 193 `unsafe` mentions, none on a path we execute. Its build script only sets SIMD cfg flags. |
| libcrux-macros | 0.0.4 | shipped | Support crate of libcrux: libcrux's proc-macros. Runs at compile time only (phase-3.md 3.0, cost 4). Badge `pre-verification`; no `unsafe`. |
| libcrux-platform | 0.0.4 | shipped | Support crate of libcrux: Compiled but never called: CPU feature detection for `libcrux-sha3`'s SIMD paths. Badge `pre-verification`; 2 `unsafe`. |
| libcrux-poly1305 | 0.0.7 | shipped | libcrux, badge `verified-hacl` (safe Rust from proven HACL* code), no `unsafe`. Poly1305, required by `libcrux-chacha20poly1305`. Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-secrets | 0.0.7 | shipped | Support crate of libcrux: libcrux's secret-integer wrapper types (`U8` is plain `u8` unless its `check-secret-independence` feature is on, which we leave off). Badge `pre-verification`; 18 `unsafe` mentions. |
| libcrux-sha2 | 0.0.9 | shipped | libcrux, badge `verified-hacl` (safe Rust from proven HACL* code), no `unsafe`. SHA-256 (FIPS 180-4): `Crypto::hash`, and the HMAC/HKDF inner hash; SHA-256, SHA-384 and SHA-512: the digests of `sha{256,384,512}WithRSAEncryption` certificate links, verified by `clazel-pkcs1`. Used by `clazel-crypto` (src/axioms.rs). |
| libcrux-sha3 | 0.0.11 | shipped | Support crate of libcrux: Compiled but never called: a non-optional dependency of `libcrux-hmac` 0.0.9 for HMAC-SHA3, which we do not use; the HMAC-SHA256 path calls only `libcrux-sha2`. Badge `pre-verification`. Taken knowingly on 2026-10-26 (verified HMAC/HKDF over unexecuted code, rather than our own HMAC/HKDF). Drop it if libcrux makes it optional. |
| libcrux-traits | 0.0.9 | shipped | Support crate of libcrux: libcrux's common traits, required by every libcrux crate used here. Badge `pre-verification`; 4 `unsafe` (`transmute` in `aead/typed_owned.rs`). |
| rand | 0.10.3 | shipped | Compiled but never called: a non-optional dependency of `libcrux-traits` (its key-generation traits). We never ask libcrux for randomness; the X25519 scalar is the caller's. Default features off. |
| rand_core | 0.10.1 | shipped | Compiled but never called: required by `rand`. |
| aho-corasick | 1.1.5 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| bumpalo | 3.20.3 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| futures-core | 0.3.34 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| futures-task | 0.3.34 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| futures-util | 0.3.34 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| js-sys | 0.3.106 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| pin-project-lite | 0.2.17 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| slab | 0.4.12 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| wasm-bindgen | 0.2.129 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| wasm-bindgen-macro | 0.2.129 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| wasm-bindgen-macro-support | 0.2.129 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| wasm-bindgen-shared | 0.2.129 | shipped | Locked but never compiled: an optional dependency, below the `cfg(hax)` chain, of a feature nothing enables. Required by ?. |
| autocfg | 1.5.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| bindgen | 0.72.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| cexpr | 0.6.0 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| chacha20 | 0.10.2 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| clang-sys | 1.9.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| core-models | 0.0.7 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| cpufeatures | 0.3.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| crabgrind | 0.3.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| either | 1.19.0 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| getrandom | 0.4.3 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| glob | 0.3.4 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| hax-lib | 0.3.7 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| hax-lib | 0.4.2 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| hax-lib-macros | 0.3.7 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| hax-lib-macros | 0.4.2 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| hax-lib-macros-types | 0.3.7 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| hax-lib-macros-types | 0.4.2 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| itertools | 0.13.0 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| libloading | 0.8.9 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| minimal-lexical | 0.2.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| nom | 7.1.3 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| num-bigint | 0.4.8 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| num-integer | 0.1.47 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| num-traits | 0.2.19 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| pastey | 0.2.3 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| pkg-config | 0.3.34 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| prettyplease | 0.2.37 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| proc-macro-error-attr2 | 2.0.0 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| proc-macro-error2 | 2.0.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| r-efi | 6.0.0 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| regex | 1.13.1 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| regex-automata | 0.4.18 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| regex-syntax | 0.8.11 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| rustc-hash | 2.1.3 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| rustversion | 1.0.23 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| shlex | 1.3.0 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| uuid | 1.29.0 | shipped | Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| windows-link | 0.2.1 | shipped | Also required by `parking_lot_core` on Windows in the test-only html5ever chain. Locked but never compiled: reached from libcrux only under `cfg(hax)` (hax's F* extraction) or `cfg(valgrind_ct_test)` (libcrux-secrets's Valgrind constant-time test), which our builds never set. Required by ?. |
| ttf-parser | 0.25.1 | test | RazrFalcon's OpenType parser (used by `rustybuzz`, `resvg` and `cosmic-text`): a reference engine in `clazel-font`'s differential test (`tests/conformance_fonts.rs`, phase-5.md item 5.9) for the table directory, metrics, `cmap`, outlines, `kern` and `GPOS` pair kerning. Used without default features, with `std` and `opentype-layout` only; it has no dependencies of its own. `rustybuzz` (item 5.11) also enables `apple-layout`, `variable-fonts`, `glyph-names` and `no-std-float`, which pulls in `core_maths`; features unify across the workspace's test builds. `#![forbid(unsafe_code)]`. Pinned to 0.25.1, its latest release. |
| read-fonts | 0.44.0 | test | Google's OpenType parser from fontations (used by Chrome's Skia through `skrifa`): the second reference engine in the same test, written independently of `ttf-parser`. Pinned to 0.44.0, the newest release whose `yoke` dependency is optional (0.45.0 makes it required, which adds `yoke`, `yoke-derive`, `zerofrom`, `zerofrom-derive`, `stable_deref_trait`, `synstructure` and `smallvec`). `cargo tree` shows four new packages below it (`font-types`, `bytemuck`, `bytemuck_derive`, rows below) and `once_cell`, `syn` 3, `quote`, `proc-macro2` and `unicode-ident`, already listed. `#![forbid(unsafe_code)]`. |
| font-types | 0.12.7 | test | fontations' scalar types (`Tag`, `GlyphId`, `F2Dot14`, …), required by `read-fonts`. Its only dependency, `bytemuck`, is enabled by `read-fonts`. |
| bytemuck | 1.25.2 | test | Plain-old-data casts, required by `read-fonts` and `font-types` (it contains `unsafe`, behind its derive's checks). |
| bytemuck_derive | 1.12.1 | test | The derive macros of `bytemuck` (proc-macro), enabled by `font-types`; it uses `syn` 3, `quote` and `proc-macro2`, already listed. |
| rustybuzz | 0.20.1 | test | HarfBuzz's shaping algorithm ported to Rust (harfbuzz/rustybuzz): the reference shaper in `clazel-layout`'s shaping differential (`tests/conformance_shaping.rs`, phase-5.md item 5.11), run with the `kern` feature only, glyph ids and advances compared. Used with `std` only (no `wasm-shaper`, so no `wasmi`). It enables `ttf-parser`'s `apple-layout`, `variable-fonts`, `glyph-names` and `no-std-float` features, which unify with `clazel-font`'s test build; besides `ttf-parser` and `bytemuck` (listed) it adds the six packages in the rows below and uses `bitflags`, `log` and `smallvec`, already listed. Pinned to 0.20.1, its latest release, whose `ttf-parser` is the 0.25.1 already listed. |
| core_maths | 0.1.1 | test | Float functions for `no_std` (`f32::sqrt` and so on through `libm`), required by `rustybuzz` and by `ttf-parser`'s `no-std-float` feature, which `rustybuzz` enables. |
| libm | 0.2.16 | shipped | The Rust port of musl's maths library, required by `core_maths` (test) and by `naga` (tooling). Classed `shipped` only because `num-traits` now has an edge to it (a feature `naga`'s `half` enables), and `num-traits` is locked under libcrux's `cfg(hax)` and `cfg(valgrind_ct_test)`, which our builds never set, so it is never compiled into the browser. No dependencies. |
| unicode-bidi-mirroring | 0.4.0 | test | The Unicode Bidi_Mirroring_Glyph property, required by `rustybuzz`. No dependencies. `#![forbid(unsafe_code)]`. |
| unicode-ccc | 0.4.0 | test | The Unicode Canonical_Combining_Class property, required by `rustybuzz`. No dependencies. `#![forbid(unsafe_code)]`. |
| unicode-properties | 0.1.5 | test | Unicode General_Category (the only feature `rustybuzz` enables), required by `rustybuzz`. No dependencies. |
| unicode-script | 0.5.9 | test | The Unicode Script property, required by `rustybuzz`. No dependencies. |
| ab_glyph_rasterizer | 0.1.10 | test | Alex Butler's coverage rasterizer (used by `ab_glyph`, `glyph_brush` and `wgpu_glyph`), a descendant of `font-rs`: the reference engine in `clazel-glyph-mask`'s differential test (`tests/conformance_masks.rs`, phase-5.md item 5.17), the same signed-area accumulation in `f32` written by another author. Used without default features but with `std`, which is its only default; `cargo tree` shows no dependencies (`libm` is optional and off). It has `unsafe` only to call its line function through a pointer chosen by CPU feature detection (all variants are the same scalar code). Pinned to 0.1.10, its latest release. |
| gif | 0.14.2 | test | image-rs's GIF decoder and encoder (used by `image`, and so by much of the Rust ecosystem), written by others: the reference engine in `clazel-gif`'s differential test (`tests/conformance_gif.rs`, phase-6.md item 6.7), whose frames and colours the shipped decoder's are compared with, exactly. Used without default features but with `std` (so no `color_quant`; `raii_no_panic` is off); its only dependency is `weezl`. Pinned to 0.14.2, its latest release when added (2026-11-16). |
| weezl | 0.1.12 | test | The LZW decoder and encoder of image-rs (also used for TIFF), required by `gif`. No dependencies. |
| yaxpeax-x86 | 2.2.1 | test | An x86 decoder (yaxpeax project, 0BSD): the reference in `clazel-x64`'s decoder differential test (jit.md items J.2 and J.3, exit criterion 3). Used without any features (its `std` would turn on `yaxpeax-arch`'s, which `yaxpeax-arm` 0.5.0 does not build with); it needs `yaxpeax-arch`, `cfg-if` and `num-traits`, all listed. It replaced `iced-x86` 1.22.0, whose decoder Miri reports as undefined behaviour under Stacked Borrows. |
| yaxpeax-arm | 0.5.0 | test | An ARM decoder (yaxpeax project, 0BSD): the reference in `clazel-a64`'s decoder differential test (jit.md items J.2 and J.4, exit criterion 3). Used without default features (no `serde`) and with `fmt`; it needs `bitvec` and `yaxpeax-arch`. |
| yaxpeax-arch | 0.3.3 | test | The architecture traits of the yaxpeax project (0BSD), required by `yaxpeax-arm` and `yaxpeax-x86`. Used without default features; its only dependency is `num-traits`, which the table lists under `shipped` (the stricter class, as it is locked under libcrux's `cfg(hax)`). |
| bitvec | 1.1.1 | test | Bit-level views of memory (MIT), required by `yaxpeax-arm`. It needs the four packages in the rows below. |
| funty | 2.0.0 | test | Fundamental-type traits (MIT), required by `bitvec`. No dependencies. |
| radium | 0.7.0 | test | Atomic and non-atomic cell abstraction (MIT), required by `bitvec`. No dependencies. |
| tap | 1.0.1 | test | Method-chaining helpers (MIT), required by `bitvec` and `wyz`. No dependencies. |
| wyz | 0.5.1 | test | A utility collection (MIT), required by `bitvec`. Its only dependency is `tap`. |
| tiny-skia | 0.12.0 | test | The 2D rasterizer of the resvg project (a port of the core of Skia, in Rust), written by others: the reference engine in `clazel-svg`'s differential test (`tests/conformance_svg.rs`, phase-6.md item 6.11a), which fills HN's two paths with it and compares the pixels with the shipped decoder's within a stated tolerance. Used without default features but with `std` (no `simd`, no `png-format`: `cargo tree` shows `arrayvec`, `arrayref`, `bytemuck`, `cfg-if`, `log` and `tiny-skia-path`). Pinned to 0.12.0, its latest release when added (2026-11-16). It is not the whole of resvg: resvg also pulls an XML parser, an image decoder and font code. |
| tiny-skia-path | 0.12.0 | test | tiny-skia's path types and path builder, required by `tiny-skia` (the paths of the differential test are built with it). Its dependencies are `arrayref`, `bytemuck` and `strict-num`. |
| arrayref | 0.3.9 | test | Macros for taking array references out of slices, required by `tiny-skia` and `tiny-skia-path`. No dependencies. |
| strict-num | 0.1.1 | test | Finite and normalised float newtypes, required by `tiny-skia-path`. No dependencies. |
| image-webp | 0.2.4 | test | image-rs's WebP decoder and encoder (used by `image`), written by others: the reference engine in `clazel-webp`'s differential test (`tests/conformance_webp.rs`, phase-6.md item 6.8), whose pixels and animation frames the shipped decoder's are compared with, exactly (alpha-blended frames within 1, a listed difference), and which decodes every stream the test's VP8L encoder makes. Default features only (it has none that matter). Its dependencies are `byteorder-lite` and `quick-error`. Pinned to 0.2.4, its latest release when added (2026-11-18). |
| byteorder-lite | 0.1.0 | test | A small reader and writer of integers in either byte order, required by `image-webp`. No dependencies. |
| quick-error | 2.0.1 | test | A macro that defines error enums, required by `image-webp`. No dependencies. |
| naga | 30.0.1 | tooling | The wgpu project's shader translator: `xtask/src/shaders.rs` compiles `clazel-gpu`'s GLSL to the committed SPIR-V with it and `cargo xtask check` confirms the two agree (phase-5.md item 5.17b: "compiled from GLSL by tooling that never ships"). No SPIR-V compiler is installed on the development machine, and this keeps the check in Rust. Features `glsl-in`, `spv-out`, and `wgsl-in`, which is unused but without which 30.0.1 does not build. |
| naga-types | 30.0.1 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| arrayvec | 0.7.8 | test | A vector with fixed capacity, required by `tiny-skia` (the reference rasterizer of `clazel-svg`'s differential test) and by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only: that use is tooling, this one reaches a browser crate through a dev-dependency, so the row takes the stricter class). |
| bit-set | 0.10.0 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| bit-vec | 0.9.1 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| cfg_aliases | 0.2.2 | tooling | Build-script helper, required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| codespan-reporting | 0.13.1 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). Formats its error messages. |
| crunchy | 0.2.4 | tooling | Required by `half`, which `naga` requires (in `xtask` only). |
| foldhash | 0.2.0 | proof | A fast hasher, required by `hashbrown` with the `default-hasher` feature, which `naga` (in `xtask` only, for `clazel-gpu`'s shaders) enables. Classed `proof` because that feature unifies onto the `hashbrown` that Verus's macros reach through `indexmap`; ghost code is erased from normal builds. No dependencies. |
| half | 2.7.1 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| pp-rs | 0.2.1 | tooling | The GLSL preprocessor, required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| rustc-hash | 1.1.0 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| spirv | 0.4.0+sdk-1.4.341.0 | tooling | SPIR-V's enumerations, required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| thiserror | 2.0.21 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| thiserror-impl | 2.0.21 | tooling | The `thiserror` derive (proc-macro), required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| unicode-width | 0.2.3 | tooling | Required by `codespan-reporting`, which `naga` requires (in `xtask` only). |
| unicode-xid | 0.2.6 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| zerocopy | 0.8.63 | tooling | Required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| zerocopy-derive | 0.8.63 | tooling | The `zerocopy` derives (proc-macro), required by `naga` (GLSL to SPIR-V for `clazel-gpu`'s shaders, in `xtask` only). |
| miniz_oxide | 0.9.1 | test | A Rust port of miniz (the DEFLATE and zlib implementation behind `flate2`, and `png`'s decoder): the reference engine in `clazel-deflate`'s differential tests (`tests/conformance_deflate.rs`), which compare its output on the vendored streams and on mutated ones. Used without default features, with `with-alloc`, so its one dependency is `adler2`. |
| adler2 | 2.0.1 | test | The Adler-32 checksum (a port of the algorithm RFC 1950 gives), required by `miniz_oxide`. No dependencies. |
| png | 0.18.1 | test | image-rs's PNG decoder and encoder (the one behind the `image` crate), written by others: the reference engine in `clazel-png`'s differential tests (`tests/conformance_png.rs`, phase-6.md item 6.4), whose RGBA8 output (with `EXPAND` and `STRIP_16`) and APNG frames the shipped decoder's are compared with, exactly; its encoder also writes some of the test streams. Default features (it has none; `zlib-rs` and the others are off). Pinned to 0.18.1, its latest release when added (2026-11-17). It has a known fault the tests work around and report: an interlaced APNG frame narrower than the canvas is written with the canvas's stride. |
| fdeflate | 0.3.7 | test | image-rs's DEFLATE decoder and compressor tuned for PNG, required by `png` (it decodes IDAT and writes `Compression::Fast` streams). Its one dependency is `simd-adler32`. |
| flate2 | 1.1.11 | test | The zlib and DEFLATE front end that `png` uses for `Compression::Balanced` and `High`, required by `png`. Default features only, so its backend is `miniz_oxide`; the `zlib-rs` backend it can use is not enabled. |
| miniz_oxide | 0.8.9 | test | A Rust port of miniz, the DEFLATE backend of `flate2`, required by `png` (feature `simd`). A second version beside 0.9.1, which `clazel-deflate`'s tests use: `png` 0.18.1 asks for 0.8. |
| crc32fast | 1.5.5 | test | The CRC-32 of PNG's chunks, required by `png` (the reference decoder checks every chunk with it). It has `unsafe` only for CPU-specific CRC instructions chosen at run time. |
| simd-adler32 | 0.3.10 | test | Adler-32 with CPU-specific instructions, required by `fdeflate` and by `miniz_oxide`'s `simd` feature. |
| zlib-rs | 0.6.8 | test | A Rust port of zlib, the optional backend of `flate2` (its `zlib-rs` feature). It is in `Cargo.lock` because `flate2` lists it, but the feature is off, so it is not compiled into any build. |
<!-- END ALLOWLIST -->

The only `shipped` package is `libc`, and only `clazel-sys` depends on it
(only on Linux). Everything else that runs in the browser is our own code. The
`test` packages are compiled only into test binaries.

## System libraries (not Cargo packages)

The allowlist covers Cargo packages. `clazel-sys` also links system libraries,
which the table cannot reach, so they are stated here:

- **macOS**: `libobjc` and the Metal, IOSurface, CoreFoundation, Foundation,
  CoreGraphics, AppKit and QuartzCore frameworks, all part of the OS.
- **Linux**: `libvulkan`, the Khronos Vulkan loader (phase-5.md item 5.17b:
  "`clazel-sys` linking only `libvulkan`"), for the GPU process. It is needed to
  build (`libvulkan-dev` on Debian and Ubuntu) and, because every binary links
  `clazel-sys`, the linker records it as needed by `clazel`, `clazel-renderer`
  and `clazel-gpu` alike: all three load `libvulkan.so.1` at start, though only
  the GPU process calls it. The loader in turn loads a driver. For software
  drawing that is Mesa's lavapipe (`mesa-vulkan-drivers`), which is C and C++
  and brings LLVM. Nothing is shipped with a release yet: both come from the
  distribution, at its versions, and CI installs the runner image's.
- **Windows**: `kernel32`, `advapi32`, `userenv`, `bcrypt`, `iphlpapi`, `user32`
  and `gdi32`, and for the GPU process `dxgi` and `d3d12` (phase-5.md item
  5.17b), all part of the OS; `DeriveCapabilitySidsFromName` is imported from
  `kernelbase.dll` by name, with no import library. Unlike Linux's
  `DT_NEEDED`, a Windows binary imports a DLL only if it references one of its
  functions, so `dxgi.dll` and `d3d12.dll` should be imported by `clazel-gpu`
  alone and not by the host or the renderer, which link `clazel-sys` and call
  none of them. **That is expected, not observed** (none of this has run), and
  it matters: the renderer runs without `win32k`, where a DLL that needs it may
  fail to load. `dumpbin /imports` on the three binaries settles it. Direct3D
  loads the adapter's driver, or WARP, which is part of Windows. The Direct3D shaders are compiled by `vkd3d-compiler` 1.19, a tool
  that is neither a Cargo package nor shipped (`xtask/src/shaders.rs`).
