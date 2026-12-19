# The Arratia–Bollobás–Sorkin interlace spectrum and the largest missing value below one third

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25390478.svg)](https://doi.org/10.5281/zenodo.25390478) · **Zenodo (PDF + archive):** [10.5281/zenodo.25390478](https://zenodo.org/records/25390478) (Concept DOI: [10.5281/zenodo.25390477](https://doi.org/10.5281/zenodo.25390477)) · **Writeup:** [kevencrick.com/p/interlace-spectrum-lean4/](https://kevencrick.com/p/interlace-spectrum-lean4/)

A Lean 4 formalization, with no dependencies beyond Lean core (`Init`), of the results of Dongxu Li and Qi Yan in *A proof of the Arratia-Bollobás-Sorkin conjecture on the interlace polynomial* (arXiv:2612.28130v1). Their paper resolves a conjecture of Richard Arratia, Béla Bollobás and Gregory B. Sorkin (*The interlace polynomial of a graph*, J. Combin. Theory Ser. B 92 (2004) 199–233). It also contains one additional result: the largest missing value below one third.

**Author of the formalization:** Keven Crick (ORCID 0009-0005-1705-5205).
**Mathematics credit:** all theorems from arXiv:2612.28130v1 are due to Li and Yan. The conjecture is due to Arratia, Bollobás and Sorkin.

## What is proved

Let G be a simple graph on n vertices with adjacency matrix A over the binary field F₂, and write r for the rank of I + A. Let q = q_G(1) be the number of nonsingular principal submatrices of A, counting the empty one. Let J_s = (2^s − (−1)^s)/3 denote the Jacobsthal numbers.

The single theorem of record is `ABS.interlace` in `InterlaceConjecture/Solution.lean`. It is a conjunction containing the following.

- **Theorem 2 (Li–Yan).** For n ≥ 1, the values with 3q > 2^n are exactly (2^n + 2^(n−r))/3 for odd 1 ≤ r ≤ n, and the attaining r is the rank of I + A. The same set arises from circle graphs.
- **Corollary 3 (Li–Yan; the Arratia–Bollobás–Sorkin conjecture).** The k largest distinct normalized values are (1 + 2^−(2i−1))/3 for 1 ≤ i ≤ k, and they appear exactly when n ≥ 2k − 1.
- **Theorem 4, Lemmas 5–9, Propositions 7 and 10, Corollary 12 (Li–Yan).**
  - q ≤ 2^(n−r)·J_r, with equality exactly when every principal submatrix has nullity at most 2. Otherwise q ≤ 2^(n−r)·(J_r − 1).
  - The even-graph completion bound N(H) ≤ J_s, where N(H) is odd, with equality exactly for cycles.
  - The toggling lemma and the structure of the equality cases.
  - The largest count below 2^n/3 is ⌊2^n/3⌋.
- **The five-cycle obstruction noted by Li and Yan** in connection with Proposition 55 of Arratia–Bollobás–Sorkin.
  - q_{C₅}(x) = 6x + 5x².
  - The closed-neighbourhood matrix of C₅ does not factor through four vertex labels.
- **Small orders.** Every positive integer below 2^n/3 occurs for 2 ≤ n ≤ 7.
- **Additional result: `ABS.Gap.first_hole`.** This extends Corollary 12 and is not stated in the paper; priority is unassessed.
  - For every n ≥ 8, no simple graph on n vertices has q = J_n − 2.
  - Every integer m with J_n − 2 < m < 2^n/3 occurs for a circle graph.
  - So J_n − 2 is the largest missing positive integer below 2^n/3. For example, it is 83 at n = 8, 169 at n = 9 and 339 at n = 10.
  - The proof is in `checks/SpectrumNote.md`.
  - **Starting point and prior data.** The bound q ≤ J_n − 2 for r = n odd already appears in Li–Yan's proof of Corollary 12 ("parity gives q_G(1) ≤ J_n − 2"); the new content here is that the value J_n − 2 is never attained for n ≥ 8, together with attainment of everything above it. Danielsen and Parker (*Interlace Polynomials: Enumeration, Unimodality, and Connections to Codes*, arXiv:0804.2576, 2008) enumerated the interlace polynomials of all graphs of order up to 12 (public database); that enumeration is prior data covering a larger range than the census described below. They do not state the value gaps.

Every count and equality is stated over the natural numbers with denominators cleared. For example, "below 2^n/3" is written 3m < 2^n.

## Scope and disclosures

1. **The bridge to the interlace polynomial is cited, not formalized.** The count q is formalized directly, as the number of nonsingular principal submatrices over F₂. The shifted polynomial is *defined* by the expansion q_G(1 + t) = Σ_S t^ν(A[S]) (equation (3) of Li–Yan, from Arratia–Bollobás–Sorkin, *A two-variable interlace polynomial*, Combinatorica 24 (2004) 567–584, Corollary 10). The original recursive definition of the interlace polynomial is not formalized. "deg q_G ≤ 2" is expressed as "every principal nullity is at most 2".
2. **Route.** The rank bound and its equality case are proved through diagonal pivots (the recurrence of Li–Yan's Remark 8, re-proved here). The paper's citations used for Lemma 5 are not needed. No lemma of the paper is assumed.
3. **Five-cycle.** Lean proves the C₅ facts stated above. Reading them as a problem with Arratia–Bollobás–Sorkin's Proposition 55 follows Li and Yan's discussion of a "difficulty" with that assertion.
4. **Not covered:** the Euler-circuit application (Section 7 of the paper) and the wheel example (Example 11). The values below the hole are not classified beyond what is stated here.

## Build and check

Requirements: Lean 4.37.0. There are no external packages.

```bash
sha256sum -c SHA256SUMS
lake build
lake env leanchecker --fresh InterlaceConjecture.Solution
```

The 23 modules in `InterlaceConjecture/` contain 5,618 lines, 328 theorems and 110 definitions. They import only `Init`, and contain no `sorry`, no `axiom` and no `native_decide`. `#print axioms` for `ABS.interlace` and 36 supporting declarations reports only `propext`, `Classical.choice` and `Quot.sound`.

**Independent checks.** These used the unmodified sources, with Lean 4.37.0 at commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d.
- **x86-64 and aarch64:** a clean `lake build` with 0 warnings, the 37 axiom reports (identical on both architectures), and a fresh kernel replay by `leanchecker`.
- **False statements rejected:** 16 deliberately false variants of the main statement were all rejected. Examples are the gap theorem from n ≥ 7 instead of 8, and no gaps through order 8.
- **Mutation testing:** An automated mutation pass generated 800 declaration mutants across all 23 modules: 757 were rejected, 2 were syntactically invalid, and 41 survived. Of the survivors, 12 are equivalent or weaker-but-true variants and 2 drop deliberately unused hypotheses. The other 27 change definitions in the one module without theorems, which a single-module re-check cannot test, so that module's definitions were also tested with separate changes, each followed by a full rebuild of the proof: all 19 changes were rejected.
- **Exhaustive enumeration:** the spectra agree with the Lean results.
  - Every graph through order 8 was enumerated up to isomorphism. The only missing value below 2^8/3 is 83.
  - Every even graph of order 9 was enumerated. This confirms that 169 = J₉ − 2 does not occur.

`checks/` holds the finite census (`sweep.py`, standard-library Python). It covers 1,252 nonempty isomorphism classes through order 7, plus the empty graph. It is a cross-check only; no Lean theorem depends on it.

## Licence

Apache-2.0 (see `LICENSE`).

## How to cite

Keven Crick, *The Arratia–Bollobás–Sorkin interlace spectrum and the largest missing value below one third* (Lean 4 formalization), 2026. Please also cite D. Li and Q. Yan, arXiv:2612.28130. See also L. E. Danielsen and M. G. Parker, arXiv:0804.2576, for the enumeration of interlace polynomials up to order 12.

---

## Manuscript & Fail-Closed Verification

- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`, Version `v1.0.0`, Apache-2.0)
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--lake /path/to/lake` for live build and `leanchecker --fresh`)
