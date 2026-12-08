//! The seccomp-BPF program generator.
//!
//! Sources (Linux v6.12, vendored under `vendor/linux/`):
//! - `Documentation/userspace-api/seccomp_filter.rst`, "Usage" (the program
//!   runs over `struct seccomp_data`), "Return values" (precedence of
//!   actions) and "Pitfalls" ("Always check the arch value!").
//! - `include/uapi/linux/seccomp.h`: `struct seccomp_data`, `SECCOMP_RET_*`.
//! - `include/uapi/linux/audit.h`: `AUDIT_ARCH_*` (see [`crate::syscalls`]).
//! - `include/uapi/asm-generic/mman-common.h`: `PROT_EXEC` (both supported
//!   architectures' `asm/mman.h` include it through the generic `mman.h`).
//! - `include/linux/syscalls.h` (`sys_mprotect`, `sys_pkey_mprotect`),
//!   `arch/x86/kernel/sys_x86_64.c` and `arch/arm64/kernel/sys.c`
//!   (`SYSCALL_DEFINE6(mmap, ...)`): `prot` is the third argument, `args[2]`.
//!
//! The program has this shape, for allowlist numbers `n_0 .. n_{N-1}`, of
//! which those also in the **no-exec** list must not ask for `PROT_EXEC`:
//!
//! ```text
//!  0        ld   [arch]                     ; seccomp_data.arch
//!  1        jeq  AUDIT_ARCH, +1, +0         ; right architecture: skip the kill
//!  2        ret  SECCOMP_RET_KILL_PROCESS   ; wrong architecture
//!  3        ld   [nr]                       ; seccomp_data.nr
//!  4+i      jeq  n_i, (N - i), +0           ; allowed: jump to ret ALLOW
//!           jeq  n_i, (N - i + 1), +0       ;   (no-exec n_i: to the prot check)
//!  4+N      ret  SECCOMP_RET_KILL_PROCESS   ; not on the list
//!  5+N      ret  SECCOMP_RET_ALLOW
//!  6+N      ld   [args[2] low word]         ; prot (only if no-exec is non-empty)
//!  7+N      jset PROT_EXEC, +1, +0          ; PROT_EXEC asked for: to the kill
//!  8+N      ret  SECCOMP_RET_ALLOW
//!  9+N      ret  SECCOMP_RET_KILL_PROCESS
//! ```
//!
//! With an empty no-exec list the program stops at `5+N`: it is exactly the
//! number-only program, so the GPU process's programs ([`gpu_program`],
//! [`gpu_hardware_program`]), which pass none, are unchanged by the argument
//! filter. The renderer's ([`renderer_program`]) passes
//! [`syscalls::NO_EXEC`] (jit.md item J.8).
//!
//! Modelling choices:
//! - The architecture is checked first, before the syscall number is read
//!   (`seccomp_filter.rst`, "Pitfalls"). Because syscall numbers are
//!   compared for equality over the full 32 bits, an x32 call (number with
//!   bit 30 set) matches nothing on the list and is killed.
//! - Everything not allowed is `SECCOMP_RET_KILL_PROCESS` (the highest
//!   precedence action, so no later filter can soften it) rather than an
//!   errno: a renderer that attempts a forbidden call is compromised or
//!   broken, and should not continue. A no-exec call that asks for
//!   `PROT_EXEC` gets the same kill.
//! - Only the low 32 bits of `args[2]` are read (both architectures are
//!   little-endian, so they are the word at byte offset 32). `PROT_EXEC` is
//!   bit 2, so whether it is set in the 64-bit argument is decided by that
//!   word alone; the high word cannot hide or add it.
//! - The filter refuses the `PROT_EXEC` bit that the caller passes. It does
//!   not model a personality under which the kernel adds `PROT_EXEC` itself
//!   (`READ_IMPLIES_EXEC`): the renderer cannot change its personality (no
//!   `personality` on the list), and the launcher that starts it is assumed
//!   not to set that one. Memory mapped executable *before* the filter goes
//!   on (the code region, jit.md J.0(b)) stays so; the filter only stops new
//!   executable memory.

use crate::bpf::SockFilter;
use crate::bpf::{
    BPF_ABS, BPF_JEQ, BPF_JMP, BPF_JSET, BPF_K, BPF_LD, BPF_MAXINSNS, BPF_RET, BPF_W,
};
use crate::syscalls::{self, Arch};

/// `SECCOMP_RET_KILL_PROCESS` (`seccomp.h`).
pub const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
/// `SECCOMP_RET_KILL_THREAD` (`seccomp.h`).
pub const SECCOMP_RET_KILL_THREAD: u32 = 0x0000_0000;
/// `SECCOMP_RET_TRAP` (`seccomp.h`).
pub const SECCOMP_RET_TRAP: u32 = 0x0003_0000;
/// `SECCOMP_RET_ERRNO` (`seccomp.h`).
pub const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
/// `SECCOMP_RET_USER_NOTIF` (`seccomp.h`).
pub const SECCOMP_RET_USER_NOTIF: u32 = 0x7fc0_0000;
/// `SECCOMP_RET_TRACE` (`seccomp.h`).
pub const SECCOMP_RET_TRACE: u32 = 0x7ff0_0000;
/// `SECCOMP_RET_LOG` (`seccomp.h`).
pub const SECCOMP_RET_LOG: u32 = 0x7ffc_0000;
/// `SECCOMP_RET_ALLOW` (`seccomp.h`).
pub const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
/// `SECCOMP_RET_ACTION_FULL` (`seccomp.h`): the bits that select the action.
pub const SECCOMP_RET_ACTION_FULL: u32 = 0xffff_0000;

/// Byte offset of `seccomp_data.nr` (`struct seccomp_data`, `seccomp.h`).
pub const OFFSET_NR: u32 = 0;
/// Byte offset of `seccomp_data.arch`.
pub const OFFSET_ARCH: u32 = 4;
/// `sizeof(struct seccomp_data)`: `int nr; __u32 arch; __u64 ip; __u64 args[6]`.
pub const SECCOMP_DATA_LEN: u32 = 64;
/// Byte offset of the low 32 bits of `seccomp_data.args[2]`: `args` starts at
/// `4 + 4 + 8 = 16`, each argument is 8 bytes, and the low word comes first
/// on a little-endian architecture.
pub const OFFSET_ARG2_LO: u32 = 32;

/// `PROT_EXEC` (`include/uapi/asm-generic/mman-common.h`).
pub const PROT_EXEC: u32 = 0x4;

/// Why a program could not be generated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenError {
    /// A conditional jump offset is 8 bits, so at most 255 syscall numbers
    /// fit in this straight-line layout (254 with a no-exec list).
    TooManySyscalls,
}

/// Number of instructions in the number-only program for `n` allowlisted
/// numbers.
pub fn program_len(n: usize) -> Result<usize, GenError> {
    program_len_no_exec(n, false)
}

/// Number of instructions in the program for `n` allowlisted numbers, with
/// the `PROT_EXEC` check if `prot_check` (a non-empty no-exec list).
pub fn program_len_no_exec(n: usize, prot_check: bool) -> Result<usize, GenError> {
    // The jump from entry `i` to the `ret ALLOW` is `n - i` <= n, and to the
    // prot check `n - i + 1` <= n + 1.
    let longest_jump = if prot_check {
        n.checked_add(1)
    } else {
        Some(n)
    };
    if longest_jump.is_none_or(|j| j > usize::from(u8::MAX)) {
        return Err(GenError::TooManySyscalls);
    }
    n.checked_add(if prot_check { 10 } else { 6 })
        .ok_or(GenError::TooManySyscalls)
}

/// Instruction `i` of the number-only program for `numbers`:
/// [`insn_at_no_exec`] with an empty no-exec list.
pub fn insn_at(audit_arch: u32, numbers: &[u32], i: usize) -> Option<SockFilter> {
    insn_at_no_exec(audit_arch, numbers, &[], i)
}

/// Instruction `i` of the program for `numbers`, in which a call whose number
/// is also in `no_exec` is allowed only if `PROT_EXEC` is clear in its third
/// argument (the layout in the module documentation), or `None` past its end
/// or if `numbers` is too long.
///
/// The program is defined pointwise so that the Kani harnesses can build it
/// in a fixed-size array without going through `Vec`; [`generate_no_exec`] is
/// this function collected.
pub fn insn_at_no_exec(
    audit_arch: u32,
    numbers: &[u32],
    no_exec: &[u32],
    i: usize,
) -> Option<SockFilter> {
    let n = numbers.len();
    let prot_check = !no_exec.is_empty();
    program_len_no_exec(n, prot_check).ok()?;
    let ld_w_abs = BPF_LD | BPF_W | BPF_ABS;
    let jeq_k = BPF_JMP | BPF_JEQ | BPF_K;
    let jset_k = BPF_JMP | BPF_JSET | BPF_K;
    let ret_k = BPF_RET | BPF_K;
    match i {
        // 0-2: the architecture check comes first.
        0 => Some(SockFilter::stmt(ld_w_abs, OFFSET_ARCH)),
        1 => Some(SockFilter::jump(jeq_k, audit_arch, 1, 0)),
        2 => Some(SockFilter::stmt(ret_k, SECCOMP_RET_KILL_PROCESS)),
        // 3: then the syscall number.
        3 => Some(SockFilter::stmt(ld_w_abs, OFFSET_NR)),
        _ => {
            // 4+j: one comparison per allowed number.
            let j = i.checked_sub(4)?;
            if let Some(nr) = numbers.get(j) {
                // To `ret ALLOW` at 5+N, or to the prot check at 6+N.
                let to_allow = n.checked_sub(j)?;
                let to = if no_exec.contains(nr) {
                    to_allow.checked_add(1)?
                } else {
                    to_allow
                };
                Some(SockFilter::jump(jeq_k, *nr, u8::try_from(to).ok()?, 0))
            } else {
                // 4+N onwards: the tail, counted from the end of the list.
                match (j.checked_sub(n)?, prot_check) {
                    (0, _) => Some(SockFilter::stmt(ret_k, SECCOMP_RET_KILL_PROCESS)),
                    (1, _) => Some(SockFilter::stmt(ret_k, SECCOMP_RET_ALLOW)),
                    (2, true) => Some(SockFilter::stmt(ld_w_abs, OFFSET_ARG2_LO)),
                    (3, true) => Some(SockFilter::jump(jset_k, PROT_EXEC, 1, 0)),
                    (4, true) => Some(SockFilter::stmt(ret_k, SECCOMP_RET_ALLOW)),
                    (5, true) => Some(SockFilter::stmt(ret_k, SECCOMP_RET_KILL_PROCESS)),
                    _ => None,
                }
            }
        }
    }
}

/// Generate the program that allows exactly the syscalls `numbers` when
/// `seccomp_data.arch` is `audit_arch`, and kills the process otherwise:
/// [`generate_no_exec`] with an empty no-exec list.
pub fn generate(audit_arch: u32, numbers: &[u32]) -> Result<Vec<SockFilter>, GenError> {
    generate_no_exec(audit_arch, numbers, &[])
}

/// Generate the program that, when `seccomp_data.arch` is `audit_arch`,
/// allows a call whose number is in `numbers`, unless the number is also in
/// `no_exec` and `PROT_EXEC` is set in its third argument; it kills the
/// process otherwise.
pub fn generate_no_exec(
    audit_arch: u32,
    numbers: &[u32],
    no_exec: &[u32],
) -> Result<Vec<SockFilter>, GenError> {
    let len = program_len_no_exec(numbers.len(), !no_exec.is_empty())?;
    debug_assert!(len <= BPF_MAXINSNS);
    (0..len)
        .map(|i| insn_at_no_exec(audit_arch, numbers, no_exec, i))
        .collect::<Option<Vec<_>>>()
        .ok_or(GenError::TooManySyscalls)
}

/// The renderer's seccomp program for `arch`, from [`syscalls::ALLOWLIST`],
/// with `mmap` and `mprotect` refused whenever they ask for `PROT_EXEC`
/// ([`syscalls::NO_EXEC`], jit.md item J.8).
pub fn renderer_program(arch: Arch) -> Result<Vec<SockFilter>, GenError> {
    generate_no_exec(
        arch.audit_arch(),
        &syscalls::numbers(arch),
        &syscalls::no_exec_numbers(arch),
    )
}

/// The GPU process's seccomp program for `arch` on a software driver (item
/// 5.21a), from [`syscalls::gpu_numbers`]: the same layout, over the renderer's
/// list and [`syscalls::GPU_EXTRA`], measured on one configuration (see
/// `GPU_EXTRA`).
pub fn gpu_program(arch: Arch) -> Result<Vec<SockFilter>, GenError> {
    generate(arch.audit_arch(), &syscalls::gpu_numbers(arch))
}

/// The GPU process's seccomp program for `arch` on a hardware driver, from
/// [`syscalls::gpu_hardware_numbers`]: [`gpu_program`]'s list and
/// [`syscalls::GPU_HARDWARE_EXTRA`]. **Not measured** (see `GPU_HARDWARE_EXTRA`).
pub fn gpu_hardware_program(arch: Arch) -> Result<Vec<SockFilter>, GenError> {
    generate(arch.audit_arch(), &syscalls::gpu_hardware_numbers(arch))
}
