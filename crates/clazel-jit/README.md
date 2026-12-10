# clazel-jit

Part of [Clazel](../../README.md). The JIT: the JS front end (bytecode →
LIR, [jit.md](../../docs/phases/jit.md) item J.10), the x86-64 and A64 back
ends (LIR → machine code, J.9), and the runtime that maps and enters the code
(J.10, J.11). The crate documentation (`src/lib.rs`, `src/front/mod.rs`,
`src/a64/mod.rs`) says what is proven, op by op and template by template.

## Proof assumptions

The crate has no axioms (no `axioms.rs`). Some refinement statements are
**conditional**: they hold under a hypothesis that is an antecedent of the
contract, not an axiom, so Verus never assumes it. A guarantee below is only
as good as its hypothesis; none of these is proven anywhere.

| Hypothesis | Exact statement | Antecedent of | Why it is not proven here |
|---|---|---|---|
| `front::spec::handler_complete(s, op)` | `fast_path(s, op) ==> handler(op_handler(op), s, op) == fast_step(s, op)` | `front::contract::lowers`, `front::contract::lowers_p` and `front::contract::lowers_c` (every lowered op that exits to a handler; for `SetProp`, also an array that hits the cache; for `Call`, a fast-callable callee whose frame does not fit the 16 slots a compiled call fills) | It is a property of the handlers, which live in `clazel-js-vm`; phase-7.md 7.8 must prove it of each. |
| `spec::fp_is_hw()` (x86-64) | `forall o, a, b: lir::fbin(o, a, b) == x64::dp_sse_add_sub_mul_div(fp_op_of(o), a, b)`, and `forall x: u32: lir::f64_of_int(signed_of(32, x)) == x64::dp_sse_cvt_int_to_fp(logext(32, x))` (`cvtsi2sd`, `spec::cvt_hw`) | `cfcontract`'s refinement of `emit_cf_blob`, for programs with `f64.add`, `sub`, `mul`, `div` or `f64.convert_i32_s` | LIR's `fbin` is uninterpreted (`clazel-lir` modelling choice 6). As an axiom it would contradict the A64 one: the two processors' NaN results differ. |
| `a64::spec::fp_is_hw_a64()` (A64) | `forall o, a, b: lir::fbin(o, a, b) == a64::spec::fp_hw(o, a, b)` (`fp_add`, `fp_sub`, `fp_mul`, `fp_div` of `clazel-a64`), and `forall x: u32: lir::f64_of_int(signed_of(32, x)) == fixed_to_fp(x, 32, 0, false, TieEven)` (`SCVTF`, `a64::spec::cvt_hw`) | `a64::cfcontract`'s refinement of `emit_cf_blob`, for programs with the same ops | As above (LIR's `f64_of_int` is uninterpreted too). Neither transcription is proven to agree with the other or with IEEE 754. |
| `front::spec::cvt_is_number()` | `forall x: u32: lir::f64_of_int(signed_of(32, x)) == js::i32_to_f64(x as i32)` | `front::contract::lowers` (the fast path with one int32 and one double operand) | LIR's `f64_of_int` is uninterpreted and the semantics' is defined; that every int32 converts exactly is not proven of either target's conversion. |
| `front::spec::fp_is_number()` | `forall f, x, y: is_double(x) && is_double(y) ==> enc_double(lir::fbin(f, x, y)) == enc_double(number_op(f, x, y))` (`number_add`, `number_subtract`, `number_multiply`, `number_divide`) | `front::contract::lowers` (the double fast path of `Add`, `Sub`, `Mul`, `Div`) | Both LIR's `fbin` and the bytecode semantics' roundings (`f64_add_finite` and the rest) are uninterpreted; it holds when the target's IEEE 754 operation is §6.1.6.1's roundTiesToEven. |

So `f64` arithmetic and conversion in compiled code, and the double fast
path (two doubles, or an int32 and a double), are proven
**only under these hypotheses**: on a target whose floating-point unit is not
the one transcribed, or whose rounding is not the semantics', the statements
say nothing.

Property access (`GetProp`, `SetProp` through the inline cache) adds no
hypothesis: `front::contract::lowers_p` is stated over
`front::propspec::rel_p`, a relation that includes the heap's byte layout
(the object table, the slot store, the cache table; `propspec`'s modelling
choices 11 to 18). That the VM's `PropStore` and the runtime's region table
establish `rel_p` on entry is not proven (they are executable Rust, tested
by `tests/jit_run.rs` and Test262 three ways), and neither is that the other
ops' lowerings leave regions 1 to 3 alone.

Calls (`Call` through the call cache) add no hypothesis either:
`front::contract::lowers_c` is stated over `front::callspec::rel_c`, which
adds the call cache in region 4 (`callspec`'s modelling choices 19 to 22).
Not proven: that the VM's cache entries name only callees its own
`enter_closure` pushes a plain frame for (`Vm::fast_callable` is executable
Rust, and the VM checks the callee again before it enters the frame), that
the runtime's region table establishes `rel_c`, and that the step budget
and the `Terminator` stop a run at the same op in every mode (tested in
`tests/jit_run.rs` and by Test262, not proven).
