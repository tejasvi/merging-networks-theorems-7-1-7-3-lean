module

/-!
# Theorem 7.1 (network size) and Theorem 7.3 of "Lead-pattern potentials and exact values of merging networks"

A standard comparator network on `m` lines (`LTP.Network m`) is a list of comparators `(lo, hi)` with `lo < hi < m`;
`Network.eval` applies them in order to a vector of natural numbers. `Merges a b N` says that `N` sorts every input
whose first `a` entries and whose next `b` entries are each nondecreasing. A general network (`GNetwork`) may put the
minimum on either line of a comparator and take its inputs and outputs in any order (the permutations `σ`, `ρ` of
`GMerges`). `MinMerge a b s` and `MinMergeGen a b s` say that `s` is the least size of a standard and of a general
network that merges `a` and `b` inputs, that is, `M(a, b) = s`.

The statements below formalize results stated in the paper "Lead-pattern potentials and exact values of merging
networks" (version 5, doi:10.5281/zenodo.23756850), the last two in its Section 9:

* `LTP.Closed.M2.M2_lower` (Theorem 7.1, its part on network size, the lower bound): every standard network that merges
  `2` and `n` inputs has at least `⌈3n/2⌉ = (3n + 1)/2` comparators (natural-number division); `LTP.Closed.M2_value`
  (Theorem 7.1, its part on network size, for general networks through the reduction of Section 9):
  `M(2, n) = ⌈3n/2⌉` for general networks;
* `LTP.Closed.Slope.slope_lower` (Theorem 7.3): for `m ≥ 1`, every standard network that merges `m` and `n` inputs
  has at least `c_m (n − m + 2) − m` comparators (in rational numbers), where `LTP.Closed.Slope.c` satisfies the
  paper's recursion `c_1 = 1` and `c_m = (c_⌈m/2⌉ + c_⌊m/2⌋)/2 + 1/2` for `m ≥ 2` (`LTP.Closed.Slope.c_one`,
  `LTP.Closed.Slope.c_rec`);
* `LTP.Closed.upper`: for all `a`, `b`, some standard network merges `a` and `b` inputs with `C(a, b)` comparators,
  Batcher's count (`LTP.Closed.C`);
* `LTP.minMerge_iff_gen`: standard and general merging networks have the same least size.

The definitions are copied verbatim from `LTP/Defs.lean`, `LTP/General.lean`, `LTP/Batcher.lean`,
`LTP/Closed/BatcherC.lean` and `LTP/Closed/Slope.lean`, and the statements, with docstrings written for this file, from
the modules that `Solution.lean` names.
-/

@[expose] public section

namespace LTP

/-- A standard comparator on `m` channels: minimum to `lo`, maximum to `hi`. -/
structure Comparator (m : Nat) where
  lo : Nat
  hi : Nat
  lt : lo < hi
  bound : hi < m

/-- A comparator network on `m` channels. Its size is its length. -/
abbrev Network (m : Nat) := List (Comparator m)

/-- Apply one comparator. -/
def Comparator.apply (c : Comparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.lo then min (v c.lo) (v c.hi) else if k = c.hi then max (v c.lo) (v c.hi) else v k

/-- Evaluate a network, first comparator first. -/
def Network.eval (N : Network m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

/-- Nondecreasing on the channels `0, …, m-1`. -/
def Sorted (m : Nat) (v : Nat → Nat) : Prop :=
  ∀ i j : Nat, i ≤ j → j < m → v i ≤ v j

/-- The first `a` entries are nondecreasing and so are the entries `a, …, a+b-1`. -/
def TwoChain (a b : Nat) (v : Nat → Nat) : Prop :=
  (∀ i j : Nat, i ≤ j → j < a → v i ≤ v j) ∧ (∀ i j : Nat, a ≤ i → i ≤ j → j < a + b → v i ≤ v j)

/-- `N` merges `(a, b)`: it sorts every input made of two sorted chains of lengths `a` and `b`. -/
def Merges (a b : Nat) (N : Network (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (N.eval v)

/-- A permutation of the channels `0, …, m-1`, with its inverse. -/
structure Perm (m : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  hf : ∀ k, k < m → f k < m
  hg : ∀ k, k < m → g k < m
  gf : ∀ k, k < m → g (f k) = k
  fg : ∀ k, k < m → f (g k) = k

/-- A generalized comparator: minimum to `p`, maximum to `q`, in either direction. -/
structure GComparator (m : Nat) where
  p : Nat
  q : Nat
  ne : p ≠ q
  hp : p < m
  hq : q < m

/-- A general comparator network on `m` channels. Its size is its length. -/
abbrev GNetwork (m : Nat) := List (GComparator m)

def GComparator.apply (c : GComparator m) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = c.p then min (v c.p) (v c.q) else if k = c.q then max (v c.p) (v c.q) else v k

def GNetwork.eval (N : GNetwork m) (v : Nat → Nat) : Nat → Nat :=
  N.foldl (fun w c => c.apply w) v

/-- `N` merges `(a, b)` with the input layout `σ` (input `k` on channel `σ k`) and the output order `ρ` (the `k`-th
smallest output on channel `ρ k`). -/
def GMerges (a b : Nat) (σ ρ : Perm (a + b)) (N : GNetwork (a + b)) : Prop :=
  ∀ v : Nat → Nat, TwoChain a b v → Sorted (a + b) (fun k => N.eval (fun c => v (σ.g c)) (ρ.f k))

/-- `s` is the least size of a standard A-then-B `(a, b)`-merging network. -/
def MinMerge (a b s : Nat) : Prop :=
  (∀ N : Network (a + b), Merges a b N → s ≤ N.length) ∧ ∃ N : Network (a + b), Merges a b N ∧ N.length = s

/-- `s` is the least size of a general `(a, b)`-merging network (any comparator directions, input layout and output
order). -/
def MinMergeGen (a b s : Nat) : Prop :=
  (∀ σ ρ : Perm (a + b), ∀ N : GNetwork (a + b), GMerges a b σ ρ N → s ≤ N.length) ∧
  ∃ σ ρ : Perm (a + b), ∃ N : GNetwork (a + b), GMerges a b σ ρ N ∧ N.length = s

/-- Batcher's comparator count `C(m, n)`. -/
def batcherC : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, m, n =>
    if m = 0 ∨ n = 0 then 0
    else if m = 1 ∧ n = 1 then 1
    else batcherC fuel ((m + 1) / 2) ((n + 1) / 2) + batcherC fuel (m / 2) (n / 2) + (m + n - 1) / 2

/-- Standard and general merging networks have the same least size: `s` is the least size of a standard network that
merges `a` and `b` inputs if and only if it is the least size of a general one. -/
theorem minMerge_iff_gen {a b s : Nat} : MinMerge a b s ↔ MinMergeGen a b s := by
  sorry

end LTP

namespace LTP.Closed

/-- Batcher's comparator count `C(m, n)`. -/
def C (m n : Nat) : Nat := batcherC (m + n) m n

/-- For all `a` and `b`, some network merges `a` and `b` inputs with `C(a, b)` comparators, Batcher's count. -/
theorem upper (a b : Nat) : ∃ N : Network (a + b), Merges a b N ∧ N.length = C a b := by
  sorry

/-- `M(2, n) = ⌈3n/2⌉ = (3n + 1)/2` (natural-number division) for every `n`, for general merging networks: Theorem 7.1,
its part on network size, for general networks through the reduction of Section 9. -/
theorem M2_value (n : Nat) : MinMergeGen 2 n ((3 * n + 1) / 2) := by
  sorry

end LTP.Closed

namespace LTP.Closed.M2

/-- Theorem 7.1, its part on network size (the lower bound): every standard network that merges `2` and `n` inputs has
at least `⌈3n/2⌉ = (3n + 1)/2` comparators (natural-number division). -/
theorem M2_lower (n : Nat) : ∀ N : Network (2 + n), Merges 2 n N → (3 * n + 1) / 2 ≤ N.length := by
  sorry

end LTP.Closed.M2

namespace LTP.Closed.Slope

/-- The depth of the halving recursion on vectors of length `l`. -/
def dep : Nat → Nat
  | 0 => 0
  | 1 => 0
  | l + 2 => dep ((l + 3) / 2) + 1
decreasing_by omega

/-- `1` if some entry is nonzero. -/
def e (a : List Nat) : Nat := if a.all (· == 0) then 0 else 1

/-- The halving potential on vectors of length `l`, times `2^(dep l)`. -/
def V (a : List Nat) : Int :=
  if h : a.length ≤ 1 then (a.sum : Int)
  else
    V (a.take ((a.length + 1) / 2)) +
      2 ^ (dep a.length - 1 - dep (a.length - (a.length + 1) / 2)) * V (a.drop ((a.length + 1) / 2)) +
      2 ^ (dep a.length - 1) * (e a : Int)
termination_by a.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- The weight of the all-active vector of length `m`, times `2^(dep m)`; `c_m = C m / 2^(dep m)`. -/
def C (m : Nat) : Int := V (List.replicate m 1)

/-- Iwata's coefficient: `c m = C m / 2^(dep m)`. -/
def c (m : Nat) : Rat := (C m : Rat) / 2 ^ dep m

/-- `c` satisfies the recursion of the paper: `c 1 = 1` (`c_one`) and `c m = (c ⌈m/2⌉ + c ⌊m/2⌋)/2 + 1/2` for `m ≥ 2`
(`c_rec`). -/
theorem c_one : c 1 = 1 := by
  sorry

/-- The recursion of `c` for `m ≥ 2`; `(m + 1)/2` and `m / 2` are `⌈m/2⌉` and `⌊m/2⌋` (natural-number division). -/
theorem c_rec {m : Nat} (hm : 2 ≤ m) : c m = (c ((m + 1) / 2) + c (m / 2)) / 2 + 1 / 2 := by
  sorry

/-- Theorem 7.3: `M(m, n) ≥ c_m (n - m + 2) - m` for every `m ≥ 1` and every `n`, in rational numbers. -/
theorem slope_lower (m n : Nat) (hm : 1 ≤ m) :
    ∀ N : Network (m + n), Merges m n N → c m * ((n : Rat) + 2 - m) - m ≤ (N.length : Rat) := by
  sorry

end LTP.Closed.Slope
