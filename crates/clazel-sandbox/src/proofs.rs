//! Kani harnesses (Tier 1). Compiled only under `cargo kani`.
//!
//! What they establish, with the interpreter in [`crate::interp`] as the model
//! of the kernel:
//!
//! - [`insn_at_no_exec`] (the generator, defined pointwise) never panics, and
//!   the program it describes validates, for any architecture value, any
//!   allowlist of 0 to 3 symbolic numbers and a no-exec list of 0 to 2
//!   symbolic numbers ([`list_0`] to [`list_3`], [`no_exec_1_1`] to
//!   [`no_exec_3_2`]); the number-only program for 255 numbers validates and
//!   256 is refused, and with a no-exec list 254 and 255 ([`limits`]).
//! - For each such pair of lists, any syscall number, architecture and
//!   arguments: the program returns `SECCOMP_RET_ALLOW` exactly when the
//!   architecture matches, the number is in the allowlist, and either the
//!   number is not in the no-exec list or `PROT_EXEC` is clear in `args[2]`;
//!   it returns `SECCOMP_RET_KILL_PROCESS` otherwise. With an empty no-exec
//!   list that is the number-only policy ([`insn_at`], the GPU programs).
//! - For the real renderer program (jit.md item J.8), on x86-64 and on
//!   aarch64: the same, for **every** 32-bit syscall number (so, in
//!   particular, every number below 1024) and **every** 64-bit `args[2]` with
//!   the right architecture, and for every other architecture value (so, in
//!   particular, the other supported architecture). In particular `mmap` and
//!   `mprotect` with `PROT_EXEC` set are killed.
//! - For the GPU process's program on a software driver (item 5.21a: the
//!   renderer's list and `GPU_EXTRA`, 33 instructions), on x86-64 and on
//!   aarch64: every other architecture value is killed, whatever the syscall
//!   number. The hardware program (one more number) has no harness;
//!   `tests/policies.rs` sweeps it. That the program
//!   allows exactly its list for every 32-bit number under the right architecture
//!   is **not** proven: a harness for it exceeded the machine's 8 GB cap during
//!   symbolic execution (4.4 million steps), so it was removed. `tests/policies.rs`
//!   sweeps every number below 1024 on both architectures instead. Neither says
//!   whether the list is right: `GPU_EXTRA` states what was measured.
//! - The validator and interpreter never panic, on any program of up to two
//!   instructions with any field values, over any data.
//!
//! Not proven here: the `Vec` plumbing of [`generate_no_exec`] (it collects
//! `insn_at_no_exec`; `tests/policies.rs` checks the collected program equals
//! the one the harnesses use). The harnesses build programs in fixed-size arrays
//! because modelling `Vec` growth made CBMC run out of memory.

use crate::bpf::SockFilter;
use crate::interp::{SeccompData, run, validate};
use crate::seccomp::{
    GenError, PROT_EXEC, SECCOMP_RET_ALLOW, SECCOMP_RET_KILL_PROCESS, insn_at, insn_at_no_exec,
    program_len, program_len_no_exec,
};
use crate::syscalls::{self, ALLOWLIST, Arch, GPU_EXTRA};

const FILLER: SockFilter = SockFilter::stmt(0, 0);

/// The number-only program for `numbers` as a fixed array of
/// `N = numbers.len() + 6`.
fn build<const N: usize>(audit_arch: u32, numbers: &[u32]) -> [SockFilter; N] {
    core::array::from_fn(|i| insn_at(audit_arch, numbers, i).unwrap_or(FILLER))
}

/// The program for `numbers` and `no_exec` as a fixed array of
/// `N = numbers.len() + 10` (or `+ 6` if `no_exec` is empty).
fn build_no_exec<const N: usize>(
    audit_arch: u32,
    numbers: &[u32],
    no_exec: &[u32],
) -> [SockFilter; N] {
    core::array::from_fn(|i| insn_at_no_exec(audit_arch, numbers, no_exec, i).unwrap_or(FILLER))
}

/// The policy: allowed exactly when the architecture matches, the number is
/// listed, and a no-exec number does not ask for `PROT_EXEC` in `args[2]`.
fn policy(arch: u32, nums: &[u32], no_exec: &[u32], data: &SeccompData) -> u32 {
    let exec = data.args[2] & u64::from(PROT_EXEC) != 0;
    if data.arch == arch && nums.contains(&data.nr) && !(no_exec.contains(&data.nr) && exec) {
        SECCOMP_RET_ALLOW
    } else {
        SECCOMP_RET_KILL_PROCESS
    }
}

/// For symbolic `L` numbers and `M` no-exec numbers: the program is
/// complete, valid, and follows [`policy`].
fn check_list<const L: usize, const M: usize, const N: usize>() {
    let arch: u32 = kani::any();
    let nums: [u32; L] = kani::any();
    let no_exec: [u32; M] = kani::any();
    assert!(program_len_no_exec(L, M > 0) == Ok(N));
    let mut i = 0;
    while i < N {
        assert!(insn_at_no_exec(arch, &nums, &no_exec, i).is_some());
        i += 1;
    }
    assert!(insn_at_no_exec(arch, &nums, &no_exec, N).is_none());
    let prog: [SockFilter; N] = build_no_exec(arch, &nums, &no_exec);
    assert!(validate(&prog).is_ok());
    let data = SeccompData {
        nr: kani::any(),
        arch: kani::any(),
        instruction_pointer: kani::any(),
        args: kani::any(),
    };
    assert!(run(&prog, &data) == Ok(policy(arch, &nums, &no_exec, &data)));
}

#[kani::proof]
#[kani::unwind(16)]
fn list_0() {
    check_list::<0, 0, 6>();
}

#[kani::proof]
#[kani::unwind(16)]
fn list_1() {
    check_list::<1, 0, 7>();
}

#[kani::proof]
#[kani::unwind(16)]
fn list_2() {
    check_list::<2, 0, 8>();
}

#[kani::proof]
#[kani::unwind(16)]
fn list_3() {
    check_list::<3, 0, 9>();
}

#[kani::proof]
#[kani::unwind(16)]
fn no_exec_0_1() {
    check_list::<0, 1, 10>();
}

#[kani::proof]
#[kani::unwind(16)]
fn no_exec_1_1() {
    check_list::<1, 1, 11>();
}

#[kani::proof]
#[kani::unwind(16)]
fn no_exec_2_1() {
    check_list::<2, 1, 12>();
}

#[kani::proof]
#[kani::unwind(16)]
fn no_exec_3_2() {
    check_list::<3, 2, 13>();
}

#[kani::proof]
fn limits() {
    assert!(program_len(255) == Ok(261));
    assert!(program_len(256) == Err(GenError::TooManySyscalls));
    let big = [0u32; 256];
    assert!(insn_at(0, &big, 0).is_none());
    // The largest accepted list: every instruction exists, the one after the
    // last does not, and every conditional jump stays inside the program.
    let max = [0u32; 255];
    let i: usize = kani::any();
    kani::assume(i <= 261);
    match insn_at(0, &max, i) {
        Some(insn) => {
            assert!(i < 261);
            if insn.code & 0x07 == crate::bpf::BPF_JMP {
                assert!(i + 1 + usize::from(insn.jt) < 261);
                assert!(i + 1 + usize::from(insn.jf) < 261);
            }
        }
        None => assert!(i == 261),
    }
    // With a no-exec list the jump to the prot check is one longer: 254
    // numbers fit, 255 do not, and every jump of the largest stays inside.
    assert!(program_len_no_exec(254, true) == Ok(264));
    assert!(program_len_no_exec(255, true) == Err(GenError::TooManySyscalls));
    assert!(insn_at_no_exec(0, &max, &[0], 0).is_none());
    let max = [0u32; 254];
    let j: usize = kani::any();
    kani::assume(j <= 264);
    match insn_at_no_exec(0, &max, &[0], j) {
        Some(insn) => {
            assert!(j < 264);
            if insn.code & 0x07 == crate::bpf::BPF_JMP {
                assert!(j + 1 + usize::from(insn.jt) < 264);
                assert!(j + 1 + usize::from(insn.jf) < 264);
            }
        }
        None => assert!(j == 264),
    }
}

const REAL: usize = 22;
const NO_EXEC: usize = 2;

/// The real renderer program for `arch` (the allowlist, with `mmap` and
/// `mprotect` refused `PROT_EXEC`), as the harnesses below check it.
fn real_program(arch: Arch) -> [SockFilter; 32] {
    assert!(ALLOWLIST.len() == REAL);
    assert!(syscalls::NO_EXEC.len() == NO_EXEC);
    let nums: [u32; REAL] =
        core::array::from_fn(|i| ALLOWLIST.get(i).map_or(0, |s| s.number(arch)));
    let no_exec: [u32; NO_EXEC] = core::array::from_fn(|i| {
        syscalls::NO_EXEC
            .get(i)
            .and_then(|name| ALLOWLIST.iter().find(|s| s.name == *name))
            .map_or(0, |s| s.number(arch))
    });
    let prog: [SockFilter; 32] = build_no_exec(arch.audit_arch(), &nums, &no_exec);
    assert!(validate(&prog).is_ok());
    prog
}

/// The real renderer program for `arch`, right architecture: every syscall
/// number and every `prot`.
fn check_real_allowlist(arch: Arch) {
    let prog = real_program(arch);
    let nr: u32 = kani::any();
    let prot: u64 = kani::any();
    let mut data = SeccompData::new(nr, arch.audit_arch());
    data.args[2] = prot;
    let got = run(&prog, &data);
    let exec = prot & u64::from(PROT_EXEC) != 0;
    if syscalls::is_allowed(arch, nr) && !(syscalls::is_no_exec(arch, nr) && exec) {
        assert!(got == Ok(SECCOMP_RET_ALLOW));
    } else {
        assert!(got == Ok(SECCOMP_RET_KILL_PROCESS));
    }
    // `mmap` and `mprotect` are the no-exec ones.
    let mmap = ALLOWLIST
        .iter()
        .find(|s| s.name == "mmap")
        .map(|s| s.number(arch));
    let mprotect = ALLOWLIST
        .iter()
        .find(|s| s.name == "mprotect")
        .map(|s| s.number(arch));
    if exec && (Some(nr) == mmap || Some(nr) == mprotect) {
        assert!(got == Ok(SECCOMP_RET_KILL_PROCESS));
    }
}

/// The real renderer program for `arch`, any other architecture value:
/// killed, whatever the syscall number and `prot`. A harness of its own, so
/// each of the two is a smaller problem for CBMC: with both in one harness,
/// CI's runner was stopped partway through the Kani step.
fn check_real_other_arch(arch: Arch) {
    let prog = real_program(arch);
    let other: u32 = kani::any();
    kani::assume(other != arch.audit_arch());
    let mut data = SeccompData::new(kani::any(), other);
    data.args[2] = kani::any();
    assert!(run(&prog, &data) == Ok(SECCOMP_RET_KILL_PROCESS));
}

#[kani::proof]
#[kani::unwind(40)]
fn real_allowlist_x86_64() {
    check_real_allowlist(Arch::X86_64);
}

#[kani::proof]
#[kani::unwind(40)]
fn real_allowlist_aarch64() {
    check_real_allowlist(Arch::Aarch64);
}

#[kani::proof]
#[kani::unwind(40)]
fn real_other_arch_x86_64() {
    check_real_other_arch(Arch::X86_64);
}

#[kani::proof]
#[kani::unwind(40)]
fn real_other_arch_aarch64() {
    check_real_other_arch(Arch::Aarch64);
}

const GPU: usize = 27;

/// The GPU process's list for `arch` as an array: the renderer's, then
/// `GPU_EXTRA`.
fn gpu_nums(arch: Arch) -> [u32; GPU] {
    core::array::from_fn(|i| {
        ALLOWLIST
            .get(i)
            .or_else(|| i.checked_sub(REAL).and_then(|j| GPU_EXTRA.get(j)))
            .map_or(0, |s| s.number(arch))
    })
}

/// The GPU process's program for `arch` kills every other architecture value,
/// whatever the syscall number.
fn check_gpu_other_arch(arch: Arch) {
    let nums = gpu_nums(arch);
    let prog: [SockFilter; 33] = build(arch.audit_arch(), &nums);
    let nr: u32 = kani::any();
    let other: u32 = kani::any();
    kani::assume(other != arch.audit_arch());
    assert!(run(&prog, &SeccompData::new(nr, other)) == Ok(SECCOMP_RET_KILL_PROCESS));
}

#[kani::proof]
#[kani::unwind(45)]
fn gpu_other_arch_x86_64() {
    check_gpu_other_arch(Arch::X86_64);
}

#[kani::proof]
#[kani::unwind(45)]
fn gpu_other_arch_aarch64() {
    check_gpu_other_arch(Arch::Aarch64);
}

#[kani::proof]
#[kani::unwind(6)]
fn interpreter_never_panics() {
    let insns: [SockFilter; 2] = [
        SockFilter {
            code: kani::any(),
            jt: kani::any(),
            jf: kani::any(),
            k: kani::any(),
        },
        SockFilter {
            code: kani::any(),
            jt: kani::any(),
            jf: kani::any(),
            k: kani::any(),
        },
    ];
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let prog = insns.get(..len).unwrap_or(&[]);
    let data = SeccompData {
        nr: kani::any(),
        arch: kani::any(),
        instruction_pointer: kani::any(),
        args: kani::any(),
    };
    let _ = validate(prog);
    let _ = run(prog, &data);
}
