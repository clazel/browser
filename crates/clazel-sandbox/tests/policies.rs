//! Behaviour of the generated policies. The exhaustive run over every
//! syscall number below 1024 is repeated here as a plain test (the Kani
//! harnesses in `src/proofs.rs` prove it for all 2^32 numbers).

use clazel_sandbox::bpf::{
    BPF_ABS, BPF_ALU, BPF_DIV, BPF_JMP, BPF_K, BPF_LD, BPF_RET, BPF_W, SockFilter,
};
use clazel_sandbox::interp::{BpfError, SeccompData, run, validate};
use clazel_sandbox::seccomp::{
    GenError, SECCOMP_RET_ALLOW, SECCOMP_RET_KILL_PROCESS, generate, renderer_program,
};
use clazel_sandbox::syscalls::{self, AUDIT_ARCH_AARCH64, AUDIT_ARCH_X86_64, Arch};
use clazel_sandbox::{landlock, namespaces, seatbelt};

/// Every syscall number normally; under Miri, every seventeenth (Miri runs
/// the interpreter slowly, and Kani covers all numbers anyway).
fn miri_step() -> usize {
    if cfg!(miri) { 17 } else { 1 }
}

#[test]
fn programs_allow_exactly_the_allowlist_below_1024() -> Result<(), String> {
    for arch in Arch::ALL {
        let prog = renderer_program(arch).map_err(|e| format!("{e:?}"))?;
        validate(&prog).map_err(|e| format!("{e:?}"))?;
        for nr in (0..1024u32).step_by(miri_step()) {
            let got = run(&prog, &SeccompData::new(nr, arch.audit_arch()));
            let want = if syscalls::is_allowed(arch, nr) {
                SECCOMP_RET_ALLOW
            } else {
                SECCOMP_RET_KILL_PROCESS
            };
            assert_eq!(got, Ok(want), "{arch:?} syscall {nr}");
        }
    }
    Ok(())
}

#[test]
fn wrong_architecture_is_killed_for_every_number() -> Result<(), String> {
    let wrong = [
        0,
        1,
        0x4000_003e,         // x86-64 without __AUDIT_ARCH_64BIT
        0xc000_003e ^ 1,     // one bit off
        0xc000_00b7 ^ 0x100, // one bit off
        u32::MAX,
        // The other supported architecture, and 32-bit x86 (EM_386 = 3, LE).
        AUDIT_ARCH_AARCH64,
        AUDIT_ARCH_X86_64,
        0x4000_0003,
    ];
    for arch in Arch::ALL {
        let prog = renderer_program(arch).map_err(|e| format!("{e:?}"))?;
        for other in wrong.iter().filter(|a| **a != arch.audit_arch()) {
            for nr in (0..1024u32).step_by(miri_step()) {
                let got = run(&prog, &SeccompData::new(nr, *other));
                assert_eq!(
                    got,
                    Ok(SECCOMP_RET_KILL_PROCESS),
                    "{arch:?} arch {other:#x} nr {nr}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn x86_64_x32_numbers_are_killed() -> Result<(), String> {
    // x32 calls arrive with arch X86_64 and bit 30 set in the number.
    let prog = renderer_program(Arch::X86_64).map_err(|e| format!("{e:?}"))?;
    for s in syscalls::ALLOWLIST {
        let nr = s.x86_64 | 0x4000_0000;
        let got = run(&prog, &SeccompData::new(nr, AUDIT_ARCH_X86_64));
        assert_eq!(got, Ok(SECCOMP_RET_KILL_PROCESS), "{}", s.name);
    }
    Ok(())
}

#[test]
fn architecture_is_checked_first() -> Result<(), String> {
    for arch in Arch::ALL {
        let prog = renderer_program(arch).map_err(|e| format!("{e:?}"))?;
        let first = prog.first().ok_or("empty program")?;
        assert_eq!(first.code, BPF_LD | BPF_W | BPF_ABS);
        assert_eq!(first.k, 4, "first instruction must load seccomp_data.arch");
        let second = prog.get(1).ok_or("short program")?;
        assert_eq!(second.code, BPF_JMP | clazel_sandbox::bpf::BPF_JEQ | BPF_K);
        assert_eq!(second.k, arch.audit_arch());
        // The instruction after the comparison kills.
        let third = prog.get(2).ok_or("short program")?;
        assert_eq!(third.code, BPF_RET | BPF_K);
        assert_eq!(third.k, SECCOMP_RET_KILL_PROCESS);
    }
    Ok(())
}

#[test]
fn generator_edges() -> Result<(), String> {
    // Empty list: nothing allowed.
    let p = generate(7, &[]).map_err(|e| format!("{e:?}"))?;
    assert_eq!(p.len(), 6);
    validate(&p).map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        run(&p, &SeccompData::new(0, 7)),
        Ok(SECCOMP_RET_KILL_PROCESS)
    );
    // 255 numbers fit; 256 do not.
    let nums: Vec<u32> = (0..255).collect();
    let p = generate(7, &nums).map_err(|e| format!("{e:?}"))?;
    validate(&p).map_err(|e| format!("{e:?}"))?;
    assert_eq!(run(&p, &SeccompData::new(0, 7)), Ok(SECCOMP_RET_ALLOW));
    assert_eq!(run(&p, &SeccompData::new(254, 7)), Ok(SECCOMP_RET_ALLOW));
    assert_eq!(
        run(&p, &SeccompData::new(255, 7)),
        Ok(SECCOMP_RET_KILL_PROCESS)
    );
    let nums: Vec<u32> = (0..256).collect();
    assert_eq!(generate(7, &nums), Err(GenError::TooManySyscalls));
    Ok(())
}

#[test]
fn validator_rejects_what_the_kernel_would() {
    let ret0 = SockFilter::stmt(BPF_RET | BPF_K, 0);
    assert_eq!(validate(&[]), Err(BpfError::BadLength));
    assert_eq!(validate(&vec![ret0; 4097]), Err(BpfError::BadLength));
    assert_eq!(
        validate(&[SockFilter::stmt(0xffff, 0)]),
        Err(BpfError::BadOpcode)
    );
    // Unaligned and out-of-range absolute loads.
    for k in [1, 2, 3, 5, 64, 68, u32::MAX] {
        let ld = SockFilter::stmt(BPF_LD | BPF_W | BPF_ABS, k);
        assert_eq!(validate(&[ld, ret0]), Err(BpfError::BadLoad), "k = {k}");
    }
    // Half-word load.
    let ldh = SockFilter::stmt(BPF_LD | clazel_sandbox::bpf::BPF_H | BPF_ABS, 0);
    assert_eq!(validate(&[ldh, ret0]), Err(BpfError::BadOpcode));
    // Jump past the end; fall off the end.
    let jmp = SockFilter::jump(BPF_JMP | clazel_sandbox::bpf::BPF_JEQ | BPF_K, 0, 2, 0);
    assert_eq!(validate(&[jmp, ret0]), Err(BpfError::BadJump));
    let ld = SockFilter::stmt(BPF_LD | BPF_W | BPF_ABS, 0);
    assert_eq!(validate(&[ret0, ld]), Err(BpfError::NoReturn));
    // Constant division by zero.
    let div0 = SockFilter::stmt(BPF_ALU | BPF_DIV | BPF_K, 0);
    assert_eq!(validate(&[div0, ret0]), Err(BpfError::BadArithmetic));
}

#[test]
fn interpreter_semantics() -> Result<(), String> {
    use clazel_sandbox::bpf::*;
    let data = SeccompData {
        nr: 5,
        arch: 9,
        instruction_pointer: 0x1111_2222_3333_4444,
        args: [0xaaaa_bbbb_cccc_dddd, 0, 0, 0, 0, 7],
    };
    let ld = |k| SockFilter::stmt(BPF_LD | BPF_W | BPF_ABS, k);
    let ret_a = SockFilter::stmt(BPF_RET | BPF_A, 0);
    // The data layout: nr, arch, ip (low, high), args (low, high).
    for (off, want) in [
        (0, 5),
        (4, 9),
        (8, 0x3333_4444),
        (12, 0x1111_2222),
        (16, 0xcccc_dddd),
        (20, 0xaaaa_bbbb),
        (56, 7),
        (60, 0),
    ] {
        assert_eq!(run(&[ld(off), ret_a], &data), Ok(want), "offset {off}");
    }
    // ld #7; add #3; mul #2; st M[1]; ldx M[1]; sub x; ret a  -> 0
    // then: ld #20; tax; ld #3; or x ... exercise TAX/TXA, ALU, scratch.
    let p = [
        SockFilter::stmt(BPF_LD | BPF_IMM, 7),
        SockFilter::stmt(BPF_ALU | BPF_ADD | BPF_K, 3),
        SockFilter::stmt(BPF_ALU | BPF_MUL | BPF_K, 2),
        SockFilter::stmt(BPF_ST, 1),
        SockFilter::stmt(BPF_LDX | BPF_MEM, 1),
        SockFilter::stmt(BPF_ALU | BPF_SUB | BPF_X, 0),
        SockFilter::stmt(BPF_RET | BPF_A, 0),
    ];
    validate(&p).map_err(|e| format!("{e:?}"))?;
    assert_eq!(run(&p, &data), Ok(0));
    let p = [
        SockFilter::stmt(BPF_LD | BPF_IMM, 20),
        SockFilter::stmt(BPF_MISC | BPF_TAX, 0),
        SockFilter::stmt(BPF_LD | BPF_LEN, 0),
        SockFilter::stmt(BPF_ALU | BPF_DIV | BPF_X, 0),
        SockFilter::stmt(BPF_MISC | BPF_TXA, 0),
        SockFilter::stmt(BPF_RET | BPF_A, 0),
    ];
    validate(&p).map_err(|e| format!("{e:?}"))?;
    assert_eq!(run(&p, &data), Ok(20));
    // Division by X = 0 faults at run time.
    let p = [
        SockFilter::stmt(BPF_LD | BPF_IMM, 20),
        SockFilter::stmt(BPF_ALU | BPF_DIV | BPF_X, 0),
        SockFilter::stmt(BPF_RET | BPF_A, 0),
    ];
    assert_eq!(run(&p, &data), Err(BpfError::BadArithmetic));
    // Conditional jumps: jgt, jge, jset with both branches.
    let jump = |op, k| {
        [
            SockFilter::stmt(BPF_LD | BPF_IMM, 8),
            SockFilter::jump(BPF_JMP | op | BPF_K, k, 1, 0),
            SockFilter::stmt(BPF_RET | BPF_K, 0),
            SockFilter::stmt(BPF_RET | BPF_K, 1),
        ]
    };
    for (op, k, taken) in [
        (BPF_JGT, 7, 1),
        (BPF_JGT, 8, 0),
        (BPF_JGE, 8, 1),
        (BPF_JGE, 9, 0),
        (BPF_JSET, 8, 1),
        (BPF_JSET, 7, 0),
        (BPF_JEQ, 8, 1),
        (BPF_JEQ, 9, 0),
    ] {
        assert_eq!(run(&jump(op, k), &data), Ok(taken), "op {op:#x} k {k}");
    }
    Ok(())
}

#[test]
fn landlock_policy_denies_everything() {
    let r = landlock::RENDERER;
    assert!(r.allows_nothing());
    assert!(r.path_rules.is_empty());
    assert_eq!(r.handled_access_fs, landlock::FS_ABI_5);
    // Every right is handled: no filesystem right is left unrestricted.
    for bit in 0..16 {
        assert_ne!(r.handled_access_fs & (1 << bit), 0, "fs bit {bit}");
    }
    // Older kernels: only the rights they know, still with no rules.
    assert_eq!(r.for_abi(0).handled_access_fs, 0);
    assert_eq!(r.for_abi(1).handled_access_fs, (1 << 13) - 1);
    assert_eq!(r.for_abi(2).handled_access_fs, (1 << 14) - 1);
    assert_eq!(r.for_abi(3).handled_access_fs, (1 << 15) - 1);
    assert_eq!(r.for_abi(4).handled_access_fs, (1 << 15) - 1);
    assert_eq!(r.for_abi(4).handled_access_net, 0b11);
    assert_eq!(r.for_abi(5).handled_access_fs, (1 << 16) - 1);
    assert_eq!(r.for_abi(5).scoped, 0);
    assert_eq!(r.for_abi(6), r);
    assert_eq!(r.for_abi(99), r);
    for abi in 0..8 {
        assert!(r.for_abi(abi).allows_nothing());
    }
}

#[test]
fn namespace_set_is_user_mount_pid_net_ipc() {
    use namespaces::Namespace::*;
    assert_eq!(namespaces::RENDERER, [User, Mount, Pid, Net, Ipc]);
    assert_eq!(namespaces::renderer_unshare_flags(), 0x7802_0000);
}

#[test]
fn seatbelt_profile_shape() {
    let p = seatbelt::renderer_profile();
    assert!(p.starts_with("(version 1)\n(deny default)\n"), "{p}");
    for rule in seatbelt::RENDERER {
        for banned in [
            "file", "network", "process", "mach", "ipc", "iokit", "system",
        ] {
            assert!(!rule.operation.contains(banned), "{}", rule.operation);
        }
        assert!(!rule.reason.is_empty());
    }
    // Balanced parentheses, every line a complete form.
    for line in p.lines() {
        assert!(line.starts_with('(') && line.ends_with(')'), "{line}");
        let open = line.matches('(').count();
        let close = line.matches(')').count();
        assert_eq!(open, close, "{line}");
    }
    assert_eq!(p.matches("(deny default)").count(), 1);
    assert!(!p.contains("(allow default)"));
}

// Item 5.21a: the GPU process's policies.

#[test]
fn gpu_programs_allow_exactly_the_gpu_list_below_1024() -> Result<(), String> {
    use clazel_sandbox::seccomp::{gpu_hardware_program, gpu_program};
    type Allowed = fn(Arch, u32) -> bool;
    for arch in Arch::ALL {
        let software = (
            gpu_program(arch),
            syscalls::GPU_EXTRA.len(),
            syscalls::is_gpu_allowed as Allowed,
        );
        let hardware = (
            gpu_hardware_program(arch),
            syscalls::GPU_EXTRA.len() + syscalls::GPU_HARDWARE_EXTRA.len(),
            syscalls::is_gpu_hardware_allowed as Allowed,
        );
        for (prog, extra, allowed) in [software, hardware] {
            let prog = prog.map_err(|e| format!("{e:?}"))?;
            validate(&prog).map_err(|e| format!("{e:?}"))?;
            assert_eq!(prog.len(), syscalls::ALLOWLIST.len() + extra + 6);
            for nr in (0..1024u32).step_by(miri_step()) {
                let got = run(&prog, &SeccompData::new(nr, arch.audit_arch()));
                let want = if allowed(arch, nr) {
                    SECCOMP_RET_ALLOW
                } else {
                    SECCOMP_RET_KILL_PROCESS
                };
                assert_eq!(got, Ok(want), "{arch:?} syscall {nr}");
                let other = match arch {
                    Arch::X86_64 => AUDIT_ARCH_AARCH64,
                    Arch::Aarch64 => AUDIT_ARCH_X86_64,
                };
                assert_eq!(
                    run(&prog, &SeccompData::new(nr, other)),
                    Ok(SECCOMP_RET_KILL_PROCESS)
                );
            }
        }
    }
    Ok(())
}

/// The GPU lists are the renderer's plus their additions: everything the renderer
/// may call, the GPU process may too; the software additions are exactly the
/// measured ones, and a hardware driver gets `ioctl` besides.
#[test]
fn gpu_list_is_the_renderers_plus_the_additions() {
    for arch in Arch::ALL {
        for s in syscalls::ALLOWLIST {
            assert!(syscalls::is_gpu_allowed(arch, s.number(arch)), "{}", s.name);
        }
        for s in syscalls::GPU_EXTRA {
            assert!(!syscalls::is_allowed(arch, s.number(arch)), "{}", s.name);
            assert!(syscalls::is_gpu_allowed(arch, s.number(arch)), "{}", s.name);
        }
        for s in syscalls::GPU_HARDWARE_EXTRA {
            assert!(
                !syscalls::is_gpu_allowed(arch, s.number(arch)),
                "{}",
                s.name
            );
            assert!(
                syscalls::is_gpu_hardware_allowed(arch, s.number(arch)),
                "{}",
                s.name
            );
        }
    }
    let names: Vec<&str> = syscalls::GPU_EXTRA.iter().map(|s| s.name).collect();
    assert_eq!(
        names,
        [
            "ftruncate",
            "sched_getaffinity",
            "set_robust_list",
            "rseq",
            "clone3"
        ]
    );
    let names: Vec<&str> = syscalls::GPU_HARDWARE_EXTRA
        .iter()
        .map(|s| s.name)
        .collect();
    assert_eq!(names, ["ioctl"]);
    // The GPU process's namespaces are the renderer's without the PID namespace.
    use clazel_sandbox::namespaces::{self, Namespace};
    assert!(!namespaces::GPU.contains(&Namespace::Pid));
    assert_eq!(
        namespaces::gpu_unshare_flags(),
        namespaces::renderer_unshare_flags() & !namespaces::CLONE_NEWPID
    );
}

/// The GPU profile is `(deny default)` and one Mach lookup, of Metal's compiler
/// service: the measured profile after the warm-up (`seatbelt.rs`, items 5.21a
/// and 5.23). No file, network, process or IOKit rule.
#[test]
fn gpu_seatbelt_profile_is_deny_default_and_the_metal_compiler() {
    assert_eq!(
        seatbelt::gpu_profile(),
        "(version 1)\n(deny default)\n\
         (allow mach-lookup (global-name \"com.apple.MTLCompilerService\"))\n"
    );
}

/// The Windows GPU policy is the renderer's less `win32k`, plus `registryRead`,
/// under its own name (the plan's measured decision).
#[test]
fn gpu_appcontainer_policy_is_the_renderers_less_win32k() {
    use clazel_sandbox::appcontainer as ac;
    let win32k = ac::MITIGATIONS
        .iter()
        .find(|m| m.name == "WIN32K_SYSTEM_CALL_DISABLE_ALWAYS_ON")
        .map(|m| m.mask);
    assert_eq!(win32k, Some(1 << 28));
    assert_eq!(
        ac::gpu_mitigation_mask(),
        ac::mitigation_mask() & !(1u64 << 28)
    );
    assert_eq!(ac::GPU_CAPABILITIES, ["registryRead"]);
    assert!(ac::CAPABILITIES.is_empty());
    assert_ne!(ac::GPU_CONTAINER_NAME, ac::CONTAINER_NAME);
    assert_eq!(ac::GPU_JOB, ac::RENDERER_JOB);
    for name in ac::GPU_WITHOUT {
        assert!(ac::MITIGATIONS.iter().any(|m| m.name == *name), "{name}");
    }
}

/// The array the Kani harnesses build for the GPU list (`proofs.rs`'s
/// `gpu_nums`: the renderer's list, then `GPU_EXTRA`) is `gpu_numbers`, and
/// `is_gpu_allowed` holds exactly for its entries.
#[test]
fn gpu_numbers_are_the_two_lists_in_order() {
    for arch in Arch::ALL {
        let want: Vec<u32> = syscalls::ALLOWLIST
            .iter()
            .chain(syscalls::GPU_EXTRA)
            .map(|s| s.number(arch))
            .collect();
        assert_eq!(syscalls::gpu_numbers(arch), want);
        assert_eq!(want.len(), 27);
        for nr in (0..1024u32).step_by(miri_step()) {
            assert_eq!(syscalls::is_gpu_allowed(arch, nr), want.contains(&nr));
        }
    }
}

// Jit.md item J.8: the renderer's argument filter on `mmap` and `mprotect`.

/// `prot` values that exercise the `PROT_EXEC` bit (0x4) in both words of the
/// 64-bit argument.
const PROTS: [u64; 12] = [
    0,
    0x1,                   // PROT_READ
    0x3,                   // PROT_READ | PROT_WRITE
    0x4,                   // PROT_EXEC
    0x5,                   // PROT_READ | PROT_EXEC
    0x7,                   // PROT_READ | PROT_WRITE | PROT_EXEC
    0xffff_fffb,           // every low bit but PROT_EXEC
    0xffff_ffff,           // every low bit
    0x4_0000_0000,         // bit 34: PROT_EXEC shifted into the high word
    0xffff_ffff_0000_0003, // high word full, PROT_EXEC clear
    0xffff_ffff_0000_0004, // high word full, PROT_EXEC set
    u64::MAX,
];

#[test]
fn renderer_program_refuses_prot_exec_on_mmap_and_mprotect() -> Result<(), String> {
    use clazel_sandbox::seccomp::PROT_EXEC;
    for arch in Arch::ALL {
        let prog = renderer_program(arch).map_err(|e| format!("{e:?}"))?;
        validate(&prog).map_err(|e| format!("{e:?}"))?;
        assert_eq!(prog.len(), syscalls::ALLOWLIST.len() + 10);
        for nr in (0..1024u32).step_by(miri_step()) {
            for prot in PROTS {
                // Every other argument full, so only args[2] can decide.
                let mut data = SeccompData::new(nr, arch.audit_arch());
                data.args = [u64::MAX, u64::MAX, prot, u64::MAX, u64::MAX, u64::MAX];
                let exec = prot & u64::from(PROT_EXEC) != 0;
                let want = if syscalls::is_allowed(arch, nr)
                    && !(syscalls::is_no_exec(arch, nr) && exec)
                {
                    SECCOMP_RET_ALLOW
                } else {
                    SECCOMP_RET_KILL_PROCESS
                };
                assert_eq!(
                    run(&prog, &data),
                    Ok(want),
                    "{arch:?} nr {nr} prot {prot:#x}"
                );
            }
        }
        // By name: mmap and mprotect are refused PROT_EXEC, allowed without it.
        for name in ["mmap", "mprotect"] {
            let s = syscalls::ALLOWLIST
                .iter()
                .find(|s| s.name == name)
                .ok_or(name)?;
            let mut data = SeccompData::new(s.number(arch), arch.audit_arch());
            data.args[2] = 0x5;
            assert_eq!(run(&prog, &data), Ok(SECCOMP_RET_KILL_PROCESS), "{name}");
            data.args[2] = 0x3;
            assert_eq!(run(&prog, &data), Ok(SECCOMP_RET_ALLOW), "{name}");
        }
    }
    Ok(())
}

/// The no-exec list is exactly `mmap` and `mprotect`, both on the allowlist,
/// and no other allowlisted call is one of the kernel's calls with a `prot`
/// argument (`pkey_mprotect`, `remap_file_pages`).
#[test]
fn no_exec_list_is_mmap_and_mprotect() {
    assert_eq!(syscalls::NO_EXEC, ["mmap", "mprotect"]);
    for name in syscalls::NO_EXEC {
        assert!(
            syscalls::ALLOWLIST.iter().any(|s| s.name == *name),
            "{name} is not on the allowlist"
        );
    }
    for name in ["pkey_mprotect", "remap_file_pages"] {
        assert!(
            !syscalls::ALLOWLIST.iter().any(|s| s.name == name),
            "{name} would need the PROT_EXEC check"
        );
    }
    for arch in Arch::ALL {
        let nums = syscalls::no_exec_numbers(arch);
        assert_eq!(nums.len(), 2);
        for nr in (0..1024u32).step_by(miri_step()) {
            assert_eq!(syscalls::is_no_exec(arch, nr), nums.contains(&nr));
        }
    }
}

/// `generate_no_exec` is `insn_at_no_exec` collected, for the programs the
/// processes use: the Kani harnesses prove the pointwise form, and this ties
/// it to what is installed.
#[test]
fn collected_programs_equal_the_pointwise_ones() -> Result<(), String> {
    use clazel_sandbox::seccomp::{gpu_hardware_program, gpu_program, insn_at, insn_at_no_exec};
    for arch in Arch::ALL {
        let a = arch.audit_arch();
        let nums = syscalls::numbers(arch);
        let no_exec = syscalls::no_exec_numbers(arch);
        let renderer = renderer_program(arch).map_err(|e| format!("{e:?}"))?;
        let pointwise: Vec<SockFilter> = (0..renderer.len())
            .map(|i| insn_at_no_exec(a, &nums, &no_exec, i))
            .collect::<Option<_>>()
            .ok_or("renderer: a missing instruction")?;
        assert_eq!(renderer, pointwise);
        assert_eq!(insn_at_no_exec(a, &nums, &no_exec, renderer.len()), None);
        for (prog, nums) in [
            (gpu_program(arch), syscalls::gpu_numbers(arch)),
            (
                gpu_hardware_program(arch),
                syscalls::gpu_hardware_numbers(arch),
            ),
        ] {
            let prog = prog.map_err(|e| format!("{e:?}"))?;
            let pointwise: Vec<SockFilter> = (0..prog.len())
                .map(|i| insn_at(a, &nums, i))
                .collect::<Option<_>>()
                .ok_or("gpu: a missing instruction")?;
            assert_eq!(prog, pointwise);
            assert_eq!(insn_at(a, &nums, prog.len()), None);
        }
    }
    Ok(())
}

/// The GPU programs keep the number-only layout of the module documentation
/// instruction for instruction (J.8 does not change them): no argument is
/// loaded, and `mmap` with `PROT_EXEC` is still allowed there.
#[test]
fn gpu_programs_keep_the_number_only_layout() -> Result<(), String> {
    use clazel_sandbox::bpf::BPF_JEQ;
    use clazel_sandbox::seccomp::{gpu_hardware_program, gpu_program};
    let ld = BPF_LD | BPF_W | BPF_ABS;
    let jeq = BPF_JMP | BPF_JEQ | BPF_K;
    let ret = BPF_RET | BPF_K;
    for arch in Arch::ALL {
        for (prog, nums) in [
            (gpu_program(arch), syscalls::gpu_numbers(arch)),
            (
                gpu_hardware_program(arch),
                syscalls::gpu_hardware_numbers(arch),
            ),
        ] {
            let prog = prog.map_err(|e| format!("{e:?}"))?;
            let n = nums.len();
            let mut want = vec![
                SockFilter::stmt(ld, 4),
                SockFilter::jump(jeq, arch.audit_arch(), 1, 0),
                SockFilter::stmt(ret, SECCOMP_RET_KILL_PROCESS),
                SockFilter::stmt(ld, 0),
            ];
            for (i, nr) in nums.iter().enumerate() {
                let to = n
                    .checked_sub(i)
                    .and_then(|t| u8::try_from(t).ok())
                    .ok_or("jump offset")?;
                want.push(SockFilter::jump(jeq, *nr, to, 0));
            }
            want.push(SockFilter::stmt(ret, SECCOMP_RET_KILL_PROCESS));
            want.push(SockFilter::stmt(ret, SECCOMP_RET_ALLOW));
            assert_eq!(prog, want, "{arch:?}");
            let mmap = syscalls::ALLOWLIST
                .iter()
                .find(|s| s.name == "mmap")
                .ok_or("mmap")?;
            let mut data = SeccompData::new(mmap.number(arch), arch.audit_arch());
            data.args[2] = 0x7;
            assert_eq!(run(&prog, &data), Ok(SECCOMP_RET_ALLOW));
        }
    }
    Ok(())
}

#[test]
fn no_exec_generator_edges() -> Result<(), String> {
    use clazel_sandbox::seccomp::{OFFSET_ARG2_LO, generate_no_exec};
    // An empty no-exec list is the number-only program.
    let nums: Vec<u32> = (0..10).collect();
    assert_eq!(generate_no_exec(7, &nums, &[]), generate(7, &nums));
    // A no-exec number that is not on the list allows nothing extra.
    let p = generate_no_exec(7, &[1, 2], &[9]).map_err(|e| format!("{e:?}"))?;
    validate(&p).map_err(|e| format!("{e:?}"))?;
    let mut d = SeccompData::new(9, 7);
    assert_eq!(run(&p, &d), Ok(SECCOMP_RET_KILL_PROCESS));
    d.nr = 2;
    d.args[2] = 4;
    assert_eq!(run(&p, &d), Ok(SECCOMP_RET_ALLOW));
    // The prot check reads the low word of args[2].
    assert!(
        p.iter()
            .any(|i| i.code == BPF_LD | BPF_W | BPF_ABS && i.k == OFFSET_ARG2_LO)
    );
    // 254 numbers fit with a no-exec list; 255 do not (but do without one).
    let nums: Vec<u32> = (0..254).collect();
    let p = generate_no_exec(7, &nums, &[0]).map_err(|e| format!("{e:?}"))?;
    validate(&p).map_err(|e| format!("{e:?}"))?;
    d = SeccompData::new(0, 7);
    d.args[2] = 4;
    assert_eq!(run(&p, &d), Ok(SECCOMP_RET_KILL_PROCESS));
    d.args[2] = 3;
    assert_eq!(run(&p, &d), Ok(SECCOMP_RET_ALLOW));
    let nums: Vec<u32> = (0..255).collect();
    assert_eq!(
        generate_no_exec(7, &nums, &[0]),
        Err(GenError::TooManySyscalls)
    );
    assert!(generate(7, &nums).is_ok());
    Ok(())
}
