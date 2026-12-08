# Vendored Linux kernel files

Verbatim copies from the Linux kernel, tag `v6.12`, commit
`adc218676eef25575469234709c2d87185ca223a` (Linus Torvalds' tree,
`torvalds/linux`). Fetched 2026-10-21 from
`https://raw.githubusercontent.com/torvalds/linux/v6.12/<path>`; the `mman*`,
`syscalls.h` and `sys*.c` files (jit.md item J.8) were fetched 2026-12-07
through the GitHub contents API at `ref=v6.12` (the tag's commit is the one
above).
The UAPI headers are `GPL-2.0 WITH Linux-syscall-note` (the UAPI exception);
the documents, `syscalls.h` and the two `.c` files are GPL-2.0. They are read
by the tests only (never compiled into the crate), which check every constant
and syscall number in `src/` against them.

| File | Kernel path | SHA-256 |
|------|-------------|---------|
| `syscall_64.tbl` | `arch/x86/entry/syscalls/syscall_64.tbl` | `980ce3115028c71c5618e7864d262017bde8103bcfe7b413147a14fd312c92ac` |
| `unistd.h` | `include/uapi/asm-generic/unistd.h` (aarch64 uses the generic table) | `aec51e459e2b113bcf8e16c99be09d5384fe3f4fa4a16100dfe0e71dbc0e172a` |
| `audit.h` | `include/uapi/linux/audit.h` (`AUDIT_ARCH_*`) | `a3397fb1b873e6621c1bd299754d02f53a11e8d9ae70def8774e7212a3bf8641` |
| `elf-em.h` | `include/uapi/linux/elf-em.h` (`EM_X86_64`, `EM_AARCH64`) | `e72cca577a97d1fccc7f4e5d37b39b401a527a97f02e589255c247b63cb227d2` |
| `seccomp.h` | `include/uapi/linux/seccomp.h` | `38a129b0b1e0c5cbae3b01bb159810a5cc290d7823d4c386f71d70b16e93d8dd` |
| `filter.h` | `include/uapi/linux/filter.h` | `8b07bc3c8bcaa4b43318c43e588e36258bdc6a80848efce51158a274b664be7b` |
| `bpf_common.h` | `include/uapi/linux/bpf_common.h` | `adc9e87d1a335379ffe3658547635904cae6ccb8b7d1e578d0c25b50aa44db04` |
| `landlock.h` | `include/uapi/linux/landlock.h` | `ea5575c369326da8fef2e62d0a9b528b45f4aa2302f836e995cb6d5c33bacc49` |
| `sched.h` | `include/uapi/linux/sched.h` (`CLONE_NEW*`) | `2081b07cee6adab443e4ba320d0ccb13db4c97bed64f3eefafbfde2f25c833a4` |
| `seccomp_filter.rst` | `Documentation/userspace-api/seccomp_filter.rst` | `cd51ec8cf62f5029614e8c14d43d52ce1b69efbdb73e1f8c7d1c93d646b06ad7` |
| `filter.rst` | `Documentation/networking/filter.rst` | `8e00fae0b10cfade9db8e0b6d99deae61a442eb4650c1a24eb0db21b0b3d4b48` |
| `landlock.rst` | `Documentation/userspace-api/landlock.rst` | `ba6c3a79aea760010b3517dc821eeb42a4a069c0c69042634d10484046864875` |
| `mman-common.h` | `include/uapi/asm-generic/mman-common.h` (`PROT_EXEC`) | `bc57ba898adce4b1659d93715f4de1279ae3b82ffbefb04d0d3f565771dedd9a` |
| `mman.h` | `include/uapi/asm-generic/mman.h` (includes `mman-common.h`) | `0de85a124712e8d11e80e59e7a2ba4d60c213ef7fb6b97416915a8b8c3aea48c` |
| `mman-x86.h` | `arch/x86/include/uapi/asm/mman.h` (includes the generic `mman.h`) | `39852a0045f6d1b75383c1377a5497de177445111c4fdb4ada5247b8896d0cc1` |
| `mman-arm64.h` | `arch/arm64/include/uapi/asm/mman.h` (includes the generic `mman.h`) | `2f078e076f10d351d7048191da0411b60e4d97e44969481ac025982897621ea6` |
| `syscalls.h` | `include/linux/syscalls.h` (`sys_mprotect`, `sys_pkey_mprotect`: `prot` is the third argument) | `cce9787d256f86dc6c5fd6f952746980517262a1fa0860393a0d6a69b358afa3` |
| `sys_x86_64.c` | `arch/x86/kernel/sys_x86_64.c` (`SYSCALL_DEFINE6(mmap, ...)` on x86-64) | `2aa7fb47d27b772e4eecb76b3d9cb4a55844425ace1f4b6d5bda814b5acf49d5` |
| `sys-arm64.c` | `arch/arm64/kernel/sys.c` (`SYSCALL_DEFINE6(mmap, ...)` on aarch64) | `f052e58e829fd4a977f7a52ce96a774051430c3a677e6d8b805694b8d466da9c` |

Not vendored, so not cited as a source: `kernel/seccomp.c`
(`seccomp_check_filter`) and `net/core/filter.c` (`bpf_check_classic`). Where
the interpreter's behaviour depends on them (what a seccomp filter may
contain, division by zero) the source says so, and the choice made is the
conservative one.
