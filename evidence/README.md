# Verification evidence for v1.0.0

The Windows and Linux runs below were made for the approved 1.0.0-rc.2 candidate. The v1.0.0 release preserves all Lean and manuscript sources, the PDF, the toolchain pin, both Python scripts, the reference audit, and the platform records byte for byte. Publication changes concern licensing, citation, documentation and checksums. The release check compares the original raw reports with the published source requests and reference.

The two native compiler targets use Lean 4.37.0-rc1, commit 0b77e12952ad39077d80d8bd6b66d601f225c321. Each run used a separate clean export, a new object directory and a new results directory. Both builds started without project proof objects. The Windows build used a fresh Git export and the installed toolchain. The Linux build used a fresh source export and a new compiler installation inside a new local container. Neither replay required Mathlib, Lake packages or an external build service.

| Platform | Compiler record | Per-module resource log |
| --- | --- | --- |
| Windows 11 x64, native Python 3.14.3 | [Windows](win/compiler.json) | [Windows guards](win/guards.json) |
| Debian 12.15 x86-64, Python 3.12.16 under Docker Desktop on WSL2 | [Linux](linux/compiler.json) | [Linux guards](linux/guards.json) |

The Linux run used a local network-disabled container. It shares the physical host with Windows. Its kernel was 6.6.87.2-microsoft-standard-WSL2. The local python:3.12-bookworm image ID was sha256:1881c05f01b230414fa4b1fc23f0ac4890a34d1ebdfddbf8e06324dc0bf02ff3. The official lean-4.37.0-rc1-linux.tar.zst SHA-256 was 2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d, checked against release metadata. The cgroup had a 5 GiB limit with no additional swap. On Windows the job limit was 5 GiB. The Windows job commit reading and sampled Linux resident usage measure different things.

All 164 module processes exited successfully on each system. Summed module wall times were 449.03 seconds on Windows and 182.06 seconds on Linux. The Windows run observed a minimum reserve of 7.255 GiB and a peak job commit of 0.532 GiB. Linux observed a minimum guest MemAvailable of 6.816 GiB and a maximum sampled compiler resident high-water mark of 0.492 GiB. No cgroup memory event counter increased. The full logs are reproducible with the README commands and are not needed as build inputs.

## Expected audit

The portable file is [reference.json](../reference.json). Its SHA-256 is

    d0baedf8ce5d309d255463a20897db817e1af31b1ead1ffe5c1d487003cbbd01

Both generated audit.json files matched this file byte for byte. The shared result is stored once. Compiler information and timing are deliberately separate. The runner's SHA-256 was 4bcb20d8dae1f61317c91d89638bf03ddbd86dfeb57621bbca42cbce8e74e92f.

Across 164 modules, 886 named source theorems and one additional definition had explicit reports. The checks included rereading every emitted report independently of the replay parser, matching it to its source request, checking the permit list and checking stderr. The counts below include the extra definition.

| Dependency set | Reports |
| --- | ---: |
| None | 27 |
| propext | 89 |
| Quot.sound | 4 |
| propext, Quot.sound | 75 |
| Classical.choice, propext | 5 |
| Classical.choice, propext, Quot.sound | 687 |
| Total | 887 |

A fresh control replay of rc.1 matched its 163 source digests and 881 reports. All were retained unchanged. The six new theorems in Structural.lean each reported exactly the three permitted axioms. In tests on separate copies of Structural.stdout the independent checker rejected duplicate or missing reports, a forbidden axiom and a change to the reported set of allowed axioms. A failed run must never be inferred to have succeeded from the presence of partial log files.

## Reproduction and limits

Use the platform commands in [README.md](../README.md). They create fresh logs for all modules. Compare the output using check.py with the results directory as its argument. For further inspection, start with Main.stdout, Envelope.stdout, Structural.stdout, Stability.stdout and Limit.stdout. The audit covers the source theorem convention and printed axiom dependencies. It does not verify the English text or independently implement the Lean kernel.

## Manuscript builds

Windows and Linux independently built all four TeX sources in fresh build directories. Both used the same cached TeX bundle v33 (6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c) and generated the LaTeX format afresh. Both builds used SOURCE_DATE_EPOCH=1798588800 with Tectonic in offline mode. Windows used 0.17.0+20260731. Linux used the official 0.17.0 x86_64 musl archive, SHA-256 8533d07f9ccbd7a65824b9e0459041bca34af1eb33daba48f59215593753a3b7.

The PDFs were identical, with SHA-256 d99dd627d2de5dfc6077a4a495b7ac01dfb2909170d0fcc1d72242600d05a0e1. The auxiliary files matched, including Theorem 3 for the sharp threshold, Lemma 1 for the finite residual estimate and Theorem 4 in Appendix A. The 23 page images from each build matched under the same Poppler renderer. The TeX logs showed no overfull boxes, missing characters or unresolved references. Windows emitted a Fontconfig startup diagnostic. It did not affect the comparative result. The compiler, standard library and TeX bundle are external tools and dependencies.
