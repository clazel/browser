# JSONTestSuite: the parsing tests

Upstream: https://github.com/nst/JSONTestSuite
Commit: 1ef36fa01286573e846ac449e8683f8833c5b26a
License: MIT (`LICENSE.md`, copied from `LICENSE` at the root of nst/JSONTestSuite)

The commit is nst/JSONTestSuite's head on 2026-12-07 (committed 2024-11-22).
Taken: all of `test_parsing/`, copied byte for byte with upstream's paths
(318 files, 354,024 bytes). Nothing else of the repository (the parsers it
drives, its results, `test_transform/`) is vendored, and nothing of it is run.

Each file is one test. Its name says what a parser of RFC 8259 must do:
`y_` accept, `n_` reject, `i_` either (implementation-defined: huge numbers,
lone surrogates, encodings other than UTF-8, deep nesting). The files are
bytes: some are not UTF-8, some are UTF-16, some have a byte order mark.

`.gitattributes` stores them without line-ending conversion.
`xtask/src/testdata/inventory.rs` converts the directory into
`tests/generated/jsontestsuite.rs`, the list of files with their sizes and
SHA-256, so an edit to any file makes it stale. To update, copy
`test_parsing/` from a newer commit, change the commit above, and run
`cargo xtask testdata`.

What it is for: `tests/conformance_jsontestsuite.rs` runs every file through
`clazel_json::parse::parse` (phase-7.md item 7.11, rule 7's conformance
evidence for tier 2). It is not a standards body's suite, but the one JSON
parsers are commonly compared on; Test262's `built-ins/JSON/parse` (vendored
in `clazel-js-lexer`'s Test262 copy) is the official one.
