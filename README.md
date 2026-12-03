# Lead-pattern potentials and exact values of merging networks: Theorem 7.1 (network size) and Theorem 7.3, in Lean

This repository uses only Lean's core library and contains Lean 4 proofs of Theorem 7.1 (as far as it concerns the size
of merging networks) and of Theorem 7.3 of the paper *Lead-pattern potentials and exact values of merging networks*,
version 5 ([doi:10.5281/zenodo.23756850](https://doi.org/10.5281/zenodo.23756850); concept DOI of all versions
[10.5281/zenodo.23719452](https://doi.org/10.5281/zenodo.23719452)). The repository also proves Batcher's upper bound
`C(a, b)` and the fact that standard and general merging networks have the same least size, two results that the
paper's Lean development proves as well (both in the paper's Section 9).

A comparator network on the lines `0, …, a + b − 1` merges `(a, b)` if it sorts every input whose first `a` entries
and whose last `b` entries are each nondecreasing; `M(a, b)` is the least number of comparators of such a network.
Batcher's odd-even merge has `C(a, b)` comparators. Yao and Yao proved `M(2, n) = ⌈3n/2⌉` in 1976, and Iwata proved in
2001 that `M(m, n)/n` tends to an explicit limit `c_m` as `n → ∞` (the limit is not formalized here). The compared
theorems are:

- **Theorem 7.1**, its part on network size (`LTP.Closed.M2.M2_lower`, the lower bound, and `LTP.Closed.M2_value`).
  For every `n`, every standard network that merges `(2, n)` has at least `⌈3n/2⌉` comparators (`⌈3n/2⌉` is
  `(3n + 1)/2` in natural-number division), and `M(2, n) = ⌈3n/2⌉` for general networks, through the reduction of
  Section 9 (hence, by `LTP.minMerge_iff_gen`, for standard ones). The paper presents its proof of Theorem 7.1 as a new
  proof of the theorem of Yao and Yao.
- **Theorem 7.3** (`LTP.Closed.Slope.slope_lower`). For `m ≥ 1` and every `n`, every standard network that merges
  `(m, n)` has at least `c_m (n − m + 2) − m` comparators (the bound is stated in rational numbers), where `c_1 = 1` and
  `c_m = (c_⌈m/2⌉ + c_⌊m/2⌋)/2 + 1/2` for `m ≥ 2`; the coefficient `LTP.Closed.Slope.c` satisfies this recursion
  (`LTP.Closed.Slope.c_one`, `LTP.Closed.Slope.c_rec`). The paper states the theorem for `m, n ≥ 1`.
- **Batcher's upper bound** (`LTP.Closed.upper`). For all `a` and `b`, some standard network merges `(a, b)` with
  `C(a, b)` comparators, where `LTP.Closed.C` is Batcher's count; the proof uses Batcher's network.
- **Standard and general networks** (`LTP.minMerge_iff_gen`). `s` is the least size of a standard network that merges
  `(a, b)`, with the first `a` inputs on the first `a` lines, if and only if `s` is the least size of a general one, in
  which a comparator may put the minimum on either of its lines and in which the inputs and outputs may be placed on the
  lines in any order.

The paper's Theorem 7.1 also gives the values of the paper's linear programs, `LTP_disj(M(2, n)) = ⌈3n/2⌉` and, for even
`n`, `LTP(M(2, n)) = 3n/2`; these values are not defined here. The paper's Lean development proves more results by the
kernel alone, among them Theorem 7.2 (`M(3, n) ≥ ⌈(7n + 3)/4⌉` for `n ≥ 8`, hence `M(3, n) = C(3, n)` for `n ≥ 8`) and
the bounds of Remark 7.9; they are not part of this repository. Of the paper's other results, the repository contains
only lemmas of the modules that the compared theorems import, among them versions of Lemma 3.3 (`edgeOK_eval` and
`no_common_step` in `LTP/Disjoint.lean`), of Lemma 3.6 (`condPlain_all` and `condDisjoint_all` in
`LTP/Closed/Typed.lean`, `phi_step` in `LTP/Closed/Phi.lean`) and of the inequality in the proof of Theorem 3.2
(`lower_bound_plain` in `LTP/Potential.lean`, `lower_bound_disjoint` in `LTP/Disjoint.lean`) and closed forms of
`C(m, n)` (in `LTP/Closed/BatcherC.lean`); they are not compared.

The statements carry no hypotheses beyond those of the paper's theorems, and Lean's kernel checks the proofs, which use
only Lean's three standard axioms. The paper is a preprint and has not been peer reviewed. The Lean proofs were written
with the help of generative AI tools (publicly available models). The author is responsible for the statements in
`Challenge.lean` and for their correspondence with the paper.

## Main statements

`Challenge.lean` copies verbatim the definitions that the statements use, and it states the seven theorems with
`sorry`. `Solution.lean` imports their proofs, and `comparator.json` lists the theorems.

| Lean | paper | file |
|---|---|---|
| `LTP.Closed.M2.M2_lower` | Theorem 7.1, its part on network size, the lower bound: `M(2, n) ≥ ⌈3n/2⌉` | `LTP/Closed/M2.lean` |
| `LTP.Closed.M2_value` | Theorem 7.1, its part on network size, `M(2, n) = ⌈3n/2⌉`, for general networks through the reduction of Section 9 | `LTP/Closed/M2Value.lean` |
| `LTP.Closed.Slope.slope_lower` | Theorem 7.3 | `LTP/Closed/Slope.lean` |
| `LTP.Closed.Slope.c_one` | Theorem 7.3, `c_1 = 1` | `LTP/Closed/Slope.lean` |
| `LTP.Closed.Slope.c_rec` | Theorem 7.3, the recursion of `c_m` for `m ≥ 2` | `LTP/Closed/Slope.lean` |
| `LTP.Closed.upper` | some standard network merges `(a, b)` with `C(a, b)` comparators (Section 9; the proof uses Batcher's network) | `LTP/Closed/BatcherC.lean` |
| `LTP.minMerge_iff_gen` | standard and general networks have the same least size (Section 9) | `LTP/General.lean` |

The definitions (in `Challenge.lean`):

- from `LTP/Defs.lean`: `Comparator m`, a pair `lo < hi < m` of lines (the definitions' docstrings say "channels"); `Network
  m`, a list of comparators (its size is its length); `Comparator.apply`, which puts the minimum of the two values on
  `lo` and the maximum on `hi`; `Network.eval`, which applies the comparators, in order, to a vector `ℕ → ℕ`; `Sorted`
  and `TwoChain`; and `Merges a b N`, which says that `N` sorts every input made of two nondecreasing chains of lengths
  `a` and `b`;
- from `LTP/General.lean`: permutations of the lines (`Perm`), general comparators and networks (`GComparator`,
  `GNetwork`), `GMerges a b σ ρ N` (the inputs on the lines given by `σ`, the sorted outputs on the lines given by
  `ρ`), and the two definitions `MinMerge a b s` and `MinMergeGen a b s`, which say that `s` is the least size of a
  standard merging network and of a general one, respectively;
- from `LTP/Batcher.lean` and `LTP/Closed/BatcherC.lean`: Batcher's recursion `batcherC` for the number of
  comparators, a function whose first argument is fuel, and `LTP.Closed.C a b = batcherC (a + b) a b`, which gives
  `batcherC` enough fuel;
- from `LTP/Closed/Slope.lean`: `V`, defined on lists of natural numbers (on a 0-1 vector of length `l`, the halving
  potential times `2^(dep l)`), with `dep` and `e`; `LTP.Closed.Slope.C m = V(1, …, 1)` for the vector of `m` ones; and
  `c m = LTP.Closed.Slope.C m / 2^(dep m)`, a rational number.

## Proof outline

The proofs follow the paper. The lower bounds come from lead-pattern potentials: the potential of the patterns of the
lines (the weights divided by the denominator) rises by at most one per comparator when the defect of the weights is at
most the denominator on every pair of incomparable staircases, so the size of a merging network is at least the
potential of its outputs minus that of its inputs (the inequality in the proof of Theorem 3.2, for merging sets;
`lower_bound_plain` in `LTP/Potential.lean`). For Theorem 7.1 the potential is typed, so one check of all pairs at
`n = 6` covers every `n` (Lemma 3.6(i); `condPlain_all` in `LTP/Closed/Typed.lean`), and `Φ`, the potential of the
outputs minus that of the inputs, is affine in `n` for `n ≥ 2` (Lemma 3.6(ii); `phi_step` in `LTP/Closed/Phi.lean`), so
its values at `n = 2` and `n = 3` determine it for `n ≥ 2`; the values at `n = 0` and `n = 1` are computed directly. For
Theorem 7.3 the potential is the halving potential, and the defect of a pair is bounded by induction on `m` with a table
of 22 keys closed under gluing (`LTP/Closed/Slope.lean`). Batcher's network is defined in `LTP/Batcher.lean` and shown
to merge by a 0-1 principle for merging (`LTP/ZeroOne.lean`), which leaves the `(a + 1)(b + 1)` two-chain inputs of 0s
and 1s; on these, `LTP/Closed/BatcherAll.lean` proves, for all `a` and `b`, that the network sorts them. A general
network becomes a standard one of the same size by relabelling the lines and untangling (`LTP/General.lean`).

## Trust base

Lean's kernel in Lean 4 `v4.35.0-rc3` (see `lean-toolchain`; the project has no dependencies), and the definitions and
statements in `Challenge.lean`. The only `sorry` terms are the proofs of the seven theorems in `Challenge.lean`, and no
Lean file of this repository declares an `axiom` or uses `native_decide` or `implemented_by` outside comments and
strings. `Axioms.lean` prints the axioms of the seven theorems; each theorem depends on `propext`, `Classical.choice`
and `Quot.sound` only.

## Building

```sh
lake build             # under a minute on 16 CPUs
lake env lean Axioms.lean
```

In a clean build on 16 CPUs (16 s), the largest process used 1.9 GB, and all processes of the build together
peaked at about 2.2 GB (summed proportional set sizes, which count shared pages once and were sampled every 2
seconds). Memory figures in this README are in decimal GB; the memory samplers report GiB and GNU time KiB.

## Comparator

`lake comparator` (with `comparator.json`) builds and exports `Challenge` and `Solution`. It checks that the statements
and the definitions that the statements use are identical in both exports and that only the permitted axioms occur, and
it replays the Solution export through nanoda and Lean's kernel. On 16 CPUs, with the project's modules already built,
it accepted the solution after 30 s. Palomar's verification also replays the export through a third checker, con-ron,
with 2 workers. With con-ron (2 workers) as the external kernel, `lake comparator` also accepted the solution
(52 s; the run peaked at about 3.3 GB, measured as in the clean build).

## Negative controls

`lake comparator` rejects a Solution whose imported proof of `M2_lower` in `LTP/Closed/M2.lean` is replaced by
`sorry` ("Illegal axiom detected: 'sorryAx'"), a Challenge in which `M2_value` states `(3n + 2)/2` instead of
`(3n + 1)/2` ("Challenge and solution theorem statement do not match: 'LTP.Closed.M2_value'"), and a Challenge whose
copy of `c` divides by `2^(dep m + 1)` instead of `2^(dep m)` ("Const does not match between challenge and target
'LTP.Closed.Slope.c'").

## Provenance

This repository is derived from the Lean sources in version 6 of the paper's Lean record
([doi:10.5281/zenodo.23822163](https://doi.org/10.5281/zenodo.23822163), directory `ltp_lean` of the archive
`ltp_lean_src.tar.gz` inside `ltp_lean_record.tar.gz`); the Lean sources of version 6 are those of version 5
([doi:10.5281/zenodo.23756852](https://doi.org/10.5281/zenodo.23756852)), the version cited by the paper. This
repository contains the import closure of the compared theorems: 15 modules of the record, placed under their module
names, and the new module `LTP/Closed/M2Value.lean` (below). The record's other modules are left out.

For the Palomar registry:

- every source file taken from the record was ported to Lean's module system: each file starts with a `module` header,
  imports modules with `public import` and opens an `@[expose] public section`;
- a new module, `LTP/Closed/M2Value.lean`, holds `M2_value`, copied from the record's `LTP/Closed/Values.lean`, a file
  that also states `M(3, n)` for `n ≥ 8` and `M(4, n)` for odd `n ≥ 3`, both from modules not in this repository;
- nothing else in the proofs changed;
- `lakefile.toml` no longer sets `precompileModules` and gains the libraries `Challenge` and `Solution`;
  `Challenge.lean`, `Solution.lean`, `comparator.json`, `Axioms.lean`, `formalization.yaml`, `CITATION.cff`,
  `.gitignore`, `.github/workflows/palomar-preflight.yml` and this README were written for this repository, and
  `LICENSE` is the text of the Apache License 2.0.

## Citation and licence

Please cite the paper (T. S. Tomar, *Lead-pattern potentials and exact values of merging networks*, Zenodo,
[doi:10.5281/zenodo.23719452](https://doi.org/10.5281/zenodo.23719452)). The repository is licensed under the Apache
License 2.0 (`LICENSE`), the licence of the Lean record.
