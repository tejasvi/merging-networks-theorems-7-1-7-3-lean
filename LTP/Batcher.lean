module

public import LTP.ZeroOne

@[expose] public section

/-!
# Batcher's odd-even merge, checked by the kernel

`oddEven fuel P m n` is Batcher's merge in place: the increasing positions `P` hold chain A on the first `m` and
chain B on the next `n`; the elements at even and at odd indices of each chain are merged recursively in place, and
the comparators `(P[2i+1], P[2i+2])`, `i < ⌊(m+n-1)/2⌋`, finish. Every comparator joins two positions of `P` in
increasing order, so the network is standard, with the A-then-B layout.

The checks evaluate networks on lists (`evalL`), which the kernel reduces quickly (`decide +kernel`, no
`native_decide`); `evalL_spec` ties `evalL` to `Network.eval`, and `merges_of_grid` reduces merging to the grid inputs.
-/

namespace LTP

/-- The elements at even indices. -/
def alt : List Nat → List Nat
  | x :: _ :: l => x :: alt l
  | [x] => [x]
  | [] => []

/-- Batcher's odd-even merge on the positions `P` (chain A: the first `m`, chain B: the next `n`). -/
def oddEven : Nat → List Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _, _ => []
  | fuel + 1, P, m, n =>
    if m = 0 ∨ n = 0 then []
    else if m = 1 ∧ n = 1 then [(P.getD 0 0, P.getD 1 0)]
    else
      oddEven fuel (alt (P.take m) ++ alt (P.drop m)) ((m + 1) / 2) ((n + 1) / 2) ++
      oddEven fuel (alt (P.take m).tail ++ alt (P.drop m).tail) (m / 2) (n / 2) ++
      (List.range ((m + n - 1) / 2)).map (fun i => (P.getD (2 * i + 1) 0, P.getD (2 * i + 2) 0))

/-- Position pairs as a network on `m` channels (invalid pairs are dropped; the length checks show that none is). -/
def mkNet (m : Nat) : List (Nat × Nat) → Network m
  | [] => []
  | (lo, hi) :: l => if h : lo < hi ∧ hi < m then ⟨lo, hi, h.1, h.2⟩ :: mkNet m l else mkNet m l

/-- Batcher's merging network for `(a, b)`. -/
def batcher (a b : Nat) : Network (a + b) := mkNet (a + b) (oddEven (a + b) (List.range (a + b)) a b)

/-- Batcher's comparator count `C(m, n)`. -/
def batcherC : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, m, n =>
    if m = 0 ∨ n = 0 then 0
    else if m = 1 ∧ n = 1 then 1
    else batcherC fuel ((m + 1) / 2) ((n + 1) / 2) + batcherC fuel (m / 2) (n / 2) + (m + n - 1) / 2

/-! ## Evaluation on lists -/

/-- A list as a vector (`0` beyond its end). -/
def toF (v : List Nat) : Nat → Nat := fun k => v.getD k 0

def applyL (c : Comparator m) (v : List Nat) : List Nat :=
  (v.set c.lo (min (v.getD c.lo 0) (v.getD c.hi 0))).set c.hi (max (v.getD c.lo 0) (v.getD c.hi 0))

def evalL (N : Network m) (v : List Nat) : List Nat := N.foldl (fun w c => applyL c w) v

theorem applyL_length (c : Comparator m) (v : List Nat) : (applyL c v).length = v.length := by
  simp [applyL]

theorem toF_applyL (c : Comparator m) (v : List Nat) (hv : v.length = m) : toF (applyL c v) = c.apply (toF v) := by
  have hlo : c.lo < v.length := by have := c.lt; have := c.bound; omega
  have hhi : c.hi < v.length := by have := c.bound; omega
  have hne : c.hi ≠ c.lo := Nat.ne_of_gt c.lt
  funext k
  simp only [toF, applyL, Comparator.apply, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : k = c.lo
  · subst h1; simp [hne, hlo]
  · by_cases h2 : k = c.hi
    · subst h2; simp [h1, hhi]
    · have h1' : c.lo ≠ k := fun e => h1 e.symm
      have h2' : c.hi ≠ k := fun e => h2 e.symm
      simp [h1, h2, h1', h2']

theorem evalL_length (N : Network m) (v : List Nat) : (evalL N v).length = v.length := by
  induction N generalizing v with
  | nil => rfl
  | cons c N ih =>
    show (evalL N (applyL c v)).length = v.length
    rw [ih, applyL_length]

theorem evalL_spec (N : Network m) (v : List Nat) (hv : v.length = m) : toF (evalL N v) = N.eval (toF v) := by
  induction N generalizing v with
  | nil => rfl
  | cons c N ih =>
    show toF (evalL N (applyL c v)) = Network.eval N (c.apply (toF v))
    rw [ih _ (by rw [applyL_length]; exact hv), toF_applyL c v hv]

/-- Nondecreasing list. -/
def sortedL : List Nat → Bool
  | x :: y :: l => decide (x ≤ y) && sortedL (y :: l)
  | _ => true

theorem sorted_of_sortedL : ∀ v : List Nat, sortedL v = true → Sorted v.length (toF v)
  | [], _ => fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)
  | [_], _ => fun i j hij hj => by
      have hj0 : j = 0 := by simp at hj; omega
      have hi0 : i = 0 := by omega
      subst hj0; subst hi0; exact Nat.le_refl _
  | x :: y :: l, h => by
      simp only [sortedL, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := sorted_of_sortedL (y :: l) h.2
      intro i j hij hj
      simp only [List.length_cons] at hj ih
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl _
        | succ j =>
          have := ih 0 j (Nat.zero_le _) (by omega)
          simp only [toF, List.getD_cons_zero, List.getD_cons_succ] at this ⊢
          omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          have := ih i j (by omega) (by omega)
          simp only [toF, List.getD_cons_succ] at this ⊢
          exact this

/-- The grid input `u a b i j` as a list. -/
def uL (a b i j : Nat) : List Nat := (List.range (a + b)).map (u a b i j)

theorem toF_uL (a b i j : Nat) : ∀ k, k < a + b → toF (uL a b i j) k = u a b i j k := by
  intro k hk
  simp [toF, uL, List.getD_eq_getElem?_getD, List.getElem?_range hk]

/-- The grid check on lists. -/
def mergesGridL (a b : Nat) (N : Network (a + b)) : Bool :=
  (List.range (a + 1)).all (fun i => (List.range (b + 1)).all (fun j => sortedL (evalL N (uL a b i j))))

theorem merges_of_mergesGridL {a b : Nat} {N : Network (a + b)} (h : mergesGridL a b N = true) : Merges a b N := by
  apply merges_of_grid
  intro i j hi hj x y hxy hy
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by omega))
  have hlen : (evalL N (uL a b i j)).length = a + b := by rw [evalL_length]; simp [uL]
  have hs := sorted_of_sortedL _ h2
  rw [hlen, evalL_spec N _ (by simp [uL])] at hs
  have hc := eval_congr N (toF_uL a b i j)
  rw [← hc x (by omega), ← hc y hy]
  exact hs x y hxy hy

end LTP
