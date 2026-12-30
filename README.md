# Nondeterministic Circuit Lower Bounds for Sparse Gap-MCSP

**James W. E. Kavanagh** · Preprint and Lean verification package v1.0.0

[alphaXiv preprint](https://www.alphaxiv.org/abs/2612.nondeterministic-circuit-lower-bounds-gap-mcsp) · [DOI](https://doi.org/10.83249/v9gw-3r43) · [PDF](Sparse.pdf) · [Release](https://github.com/jwekavanagh/sparse-gap-mcsp/releases/tag/v1.0.0) · [Verification ZIP](https://github.com/jwekavanagh/sparse-gap-mcsp/releases/download/v1.0.0/sparse-gap-mcsp-1.0.0.zip) · [Release checksums](https://github.com/jwekavanagh/sparse-gap-mcsp/releases/download/v1.0.0/SHA256SUMS)

Appendix A gives a shorter proof of the leading coefficient two and the witness-read tradeoff. The [audit](AUDIT.md), [proof map](CORRESPONDENCE.md) and [literature comparison](LITERATURE.md) describe the scope of the result.

For N = 2^n, let L be the largest mandatory YES size and U the first mandatory NO size. Assume L < U, (n−L)₊ = o(n) and U log₂(n+U) = o(N). For each positive integer D, eventually every existential verifier satisfies

    (83D−1)N ≤ 40DG.

The cutoff is uniform over every finite witness length, gate count and ordering of the truth table. The verifier may use any binary Boolean mask. The inner circuit has an unsigned output and no witnesses. In the normalized chain the stronger left side is (83D−1)N + 37DQ, where Q sums raw reads above two separately for each input. G then denotes the chain's binary area. The bound on Q does not refer to redundant reads of the original description.

For a fixed normalized family of linear area the two inequalities give

    G ≥ max{(83N + 37Q)/40, 2N + Q + B} − o(N).

B sums max(1, floor(r/2)) for each witness bit with r positive reads. Total witness reads W satisfy W ≤ 3B. At G ≤ (83/40 + o(1))N this forces Q = o(N), B ≤ (3/40 + o(1))N and W ≤ (9/40 + o(1))N. The same normalized family is used for every precision. No upper bound on the supplied witness length is assumed.

## Entry points

| File | Declaration | Scope |
| --- | --- | --- |
| [Structural.lean](Structural.lean) | Sparse.Surplus.family | Both asymptotic conclusions of Corollary 1 |
| [Structural.lean](Structural.lean) | Sparse.Surplus.jointBound, nearReads | Uniform finite-precision statements |
| [Structural.lean](Structural.lean) | Sparse.Surplus.normalizeFamily | Choose one size-nonincreasing normalization before varying precision |
| [Main.lean](Main.lean) | Sparse.Surplus.leading | Gate count from Circuit and Gap |
| [Envelope.lean](Envelope.lean) | Sparse.Surplus.allSizes | Every Clean, Small chain, including size above 3N |
| [Envelope.lean](Envelope.lean) | Sparse.Surplus.envelope | One normalization with both separate inequalities |
| [Limit.lean](Limit.lean) | Sparse.Lower.leadingTwo | Leading-two alternative |
| [Stability.lean](Stability.lean) | Sparse.Stability.stability | Normalized witness credit |
| [Residual.lean](Residual.lean) | Sparse.Split.residual | Finite weighted read-twice lemma |

## Clean replay

Use a short writable path on Windows x64 or Linux x86-64. Install 64-bit Python 3.10 or later and [Elan](https://github.com/leanprover/elan) or the [official Lean release](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1). With Elan, run this once from the checkout while online.

    elan toolchain install leanprover/lean4:v4.37.0-rc1

With a standalone compiler put its bin directory first on PATH. Run `lean --version` and confirm Lean 4.37.0-rc1, commit 0b77e12952ad39077d80d8bd6b66d601f225c321. There are no Mathlib, Lake build, pip or network dependencies once the compiler is installed. Use a new output directory every time. Before running scripts, compare the downloaded ZIP with the SHA256SUMS release asset. The SHA256SUMS file inside the ZIP covers the extracted files.

**PowerShell**

    python -X utf8 -B check.py
    if ($LASTEXITCODE) { throw "Integrity check failed" }
    python -X utf8 -B replay.py results-win
    if ($LASTEXITCODE) { throw "Lean replay failed" }
    python -X utf8 -B check.py results-win
    if ($LASTEXITCODE) { throw "Result comparison failed" }

**Linux shell**

    set -eu
    sha256sum -c SHA256SUMS
    python3 -X utf8 -B check.py
    python3 -X utf8 -B replay.py results-linux
    python3 -X utf8 -B check.py results-linux
    cmp reference.json results-linux/audit.json

The expected last line of replay is “Audited 887 declarations across 164 modules.” A successful run creates audit.json with byte-identical contents to [reference.json](reference.json), compiler.json, guards.json and a stdout/stderr pair per module. The reference records normalized axiom sets and SHA-256 digests of all proof sources. The native compiler target, Python version, elapsed times and memory observations are platform specific. See [verification evidence](evidence/README.md).

## Isolation and interpretation

Each run checks the inventory against the reference, rejects local object files at the source root, sets LEAN_PATH to a new temporary directory and compiles one module at a time with one Lean thread. It checks direct reports for all 886 explicit source theorems and one definition. The only permitted dependencies on axioms are propext, Classical.choice and Quot.sound. The separate checker traverses imports from Structural and checks finite arithmetic. When given a results directory, it also reads each raw compiler report and reconciles it with the source requests and reference. It is intended for these sources and their declaration style. Checksums detect changed bytes but do not authenticate an independently replaced manifest.

The runner uses a per-checkout lock, a 1,800-second timeout per module and a 3 GiB available-memory reserve. Windows checks physical and commit availability and uses a 5 GiB job commit limit with a short start-to-assignment interval. The runner requests 64 MiB thread stacks on Linux because the default virtual reservations can exhaust the address limit even when resident usage is small. Linux checks MemAvailable and sets a 5 GiB address-space limit on the compiler process. It samples resident high-water usage and kills the process group on a guard stop. In containers the guest memory reading can exceed the cgroup allowance. Use a separate container memory limit if needed. Avoid concurrent verification jobs. Inspect logs after a stop, restore resources and choose a fresh directory. No previous proof objects are resumed.

## Manuscript sources

[Sparse.tex](Sparse.tex) includes Reduction.tex, ReadTwice.tex and Appendix.tex. The manuscript can be rebuilt in a separate copy with Tectonic 0.17.0. Use SOURCE_DATE_EPOCH=1798588800 for the reference timestamp. On PowerShell set `$env:SOURCE_DATE_EPOCH='1798588800'` and on Linux use `export SOURCE_DATE_EPOCH=1798588800`. With a populated TeX bundle run

    tectonic --only-cached Sparse.tex

Omit --only-cached on the first run if bundle downloads are needed. Bundle and font differences can affect PDF bytes. Lean verification does not depend on TeX. Use a separate copy for rebuilds to preserve the checksum comparison.

## Citation

James W. E. Kavanagh. *Nondeterministic Circuit Lower Bounds for Sparse Gap-MCSP*. [alphaXiv preprint](https://www.alphaxiv.org/abs/2612.nondeterministic-circuit-lower-bounds-gap-mcsp), 30 December 2026. DOI [10.83249/v9gw-3r43](https://doi.org/10.83249/v9gw-3r43).

```bibtex
@misc{kavanaghSparseGap,
  author = {Kavanagh, James W. E.},
  title = {{Nondeterministic Circuit Lower Bounds for Sparse Gap-MCSP}},
  year = {2026},
  publisher = {alphaXiv},
  note = {Preprint},
  doi = {10.83249/v9gw-3r43},
  url = {https://www.alphaxiv.org/abs/2612.nondeterministic-circuit-lower-bounds-gap-mcsp}
}
```

For the Lean verification software, cite [version 1.0.0](https://github.com/jwekavanagh/sparse-gap-mcsp/releases/tag/v1.0.0) separately. The DOI identifies the manuscript. [citation.bib](citation.bib) contains both entries, and [CITATION.cff](CITATION.cff) lists the preprint as the preferred citation.

## Licensing

Copyright 2026 James W. E. Kavanagh. See [NOTICE](NOTICE) for attribution and scope.

- The Lean development, verification scripts, configuration, evidence and supporting documentation are licensed under the [Apache License 2.0](LICENSE).
- The manuscript [Sparse.pdf](Sparse.pdf) and its four LaTeX sources ([Sparse.tex](Sparse.tex), [Reduction.tex](Reduction.tex), [ReadTwice.tex](ReadTwice.tex) and [Appendix.tex](Appendix.tex)) are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

## AI disclosure and review status

OpenAI Codex assisted with mathematical development, Lean proofs, verification, adversarial checking, literature review, writing, consolidation and release preparation. The formal checks cover the Lean statements. The AI-assisted audit does not constitute external peer review.
