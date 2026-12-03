module

public import LTP.Closed.BatcherAll
public import LTP.General

@[expose] public section

/-!
# Batcher's comparator count in closed form

`batcherC` does not depend on its fuel once the fuel is at least `m + n` (`batcherC_fuel`). This gives Batcher's
recursion for `C m n = batcherC (m + n) m n` (`C_rec`) and from it the closed forms `C 2 n = ⌈3n/2⌉`,
`C 3 n = ⌈(7n+3)/4⌉` for `n ≥ 1`, `C 4 n = 2n+2` for odd `n`, and `C 5 n` for `n = 8k+7, 8k+6, 8k, 8k+1, 8k+5`.
With `batcher_merges`, Batcher's network is a merging network of size `C a b` (`upper`).
-/

namespace LTP.Closed

open LTP.Closed.Bat

theorem batcherC_fuel : ∀ (fuel fuel' m n : Nat), m + n ≤ fuel → m + n ≤ fuel' →
    batcherC fuel m n = batcherC fuel' m n := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' m n h _
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨by omega, by omega⟩
    cases fuel' <;> simp [batcherC]
  | succ f ih =>
    intro fuel' m n h h'
    cases fuel' with
    | zero =>
      obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨by omega, by omega⟩
      simp [batcherC]
    | succ f' =>
      rw [batcherC, batcherC]
      by_cases h0 : m = 0 ∨ n = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h11 : m = 1 ∧ n = 1
        · rw [ite_eq_left h11, ite_eq_left h11]
        · rw [ite_eq_right h11, ite_eq_right h11, ih f' _ _ (by omega) (by omega), ih f' _ _ (by omega) (by omega)]

/-- Batcher's comparator count `C(m, n)`. -/
def C (m n : Nat) : Nat := batcherC (m + n) m n

theorem C_zero_left (n : Nat) : C 0 n = 0 := by
  unfold C; cases n <;> simp [batcherC]

theorem C_rec {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (h11 : ¬(m = 1 ∧ n = 1)) :
    C m n = C ((m + 1) / 2) ((n + 1) / 2) + C (m / 2) (n / 2) + (m + n - 1) / 2 := by
  unfold C
  obtain ⟨f, hf⟩ : ∃ f, m + n = f + 1 := ⟨m + n - 1, by omega⟩
  rw [show batcherC (m + n) m n = batcherC (f + 1) m n by rw [hf], batcherC, ite_eq_right (by omega),
    ite_eq_right h11, batcherC_fuel f ((m + 1) / 2 + (n + 1) / 2) _ _ (by omega) (by omega),
    batcherC_fuel f (m / 2 + n / 2) _ _ (by omega) (by omega)]

theorem C_one : ∀ n, C 1 n = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
    · rw [C_rec (by omega) (by omega) (by omega)]
      simp only [show (1 + 1) / 2 = 1 from rfl, show (1 : Nat) / 2 = 0 from rfl]
      rw [ih ((n + 1) / 2) (by omega), C_zero_left]
      omega

theorem C_two (n : Nat) : C 2 n = (3 * n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · rw [C_rec (by omega) hn (by omega)]
    simp only [show (2 + 1) / 2 = 1 from rfl]
    rw [C_one, C_one]
    omega

theorem C_three {n : Nat} (hn : 1 ≤ n) : C 3 n = (7 * n + 6) / 4 := by
  rw [C_rec (by omega) hn (by omega)]
  simp only [show (3 + 1) / 2 = 2 from rfl, show (3 : Nat) / 2 = 1 from rfl]
  rw [C_two, C_one]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> omega

theorem C_four_odd {n : Nat} (hn : 1 ≤ n) (hodd : n % 2 = 1) : C 4 n = 2 * n + 2 := by
  rw [C_rec (by omega) hn (by omega)]
  simp only [show (4 + 1) / 2 = 2 from rfl]
  rw [C_two, C_two]
  omega

theorem C_five_8k7 (k : Nat) : C 5 (8 * k + 7) = 17 * k + 18 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (5 + 1) / 2 = 3 from rfl, show (5 : Nat) / 2 = 2 from rfl]
  rw [C_three (by omega), C_two]
  omega

theorem C_five_8k6 (k : Nat) : C 5 (8 * k + 6) = 17 * k + 16 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (5 + 1) / 2 = 3 from rfl, show (5 : Nat) / 2 = 2 from rfl]
  rw [C_three (by omega), C_two]
  omega

theorem C_five_8k {k : Nat} (hk : 1 ≤ k) : C 5 (8 * k) = 17 * k + 3 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (5 + 1) / 2 = 3 from rfl, show (5 : Nat) / 2 = 2 from rfl]
  rw [C_three (by omega), C_two]
  omega

theorem C_five_8k1 (k : Nat) : C 5 (8 * k + 1) = 17 * k + 5 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (5 + 1) / 2 = 3 from rfl, show (5 : Nat) / 2 = 2 from rfl]
  rw [C_three (by omega), C_two]
  omega

theorem C_five_8k5 (k : Nat) : C 5 (8 * k + 5) = 17 * k + 13 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (5 + 1) / 2 = 3 from rfl, show (5 : Nat) / 2 = 2 from rfl]
  rw [C_three (by omega), C_two]
  omega

theorem C_six_8k {k : Nat} (hk : 1 ≤ k) : C 6 (8 * k) = 18 * k + 4 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (6 + 1) / 2 = 3 from rfl]
  rw [C_three (by omega), C_three (by omega)]
  omega

theorem C_six_8k6 (k : Nat) : C 6 (8 * k + 6) = 18 * k + 17 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (6 + 1) / 2 = 3 from rfl]
  rw [C_three (by omega), C_three (by omega)]
  omega

theorem C_six_8k7 (k : Nat) : C 6 (8 * k + 7) = 18 * k + 20 := by
  rw [C_rec (by omega) (by omega) (by omega)]
  simp only [show (6 + 1) / 2 = 3 from rfl]
  rw [C_three (by omega), C_three (by omega)]
  omega

/-- Batcher's network gives a merging network of size `C(a, b)`, for all `a` and `b`. -/
theorem upper (a b : Nat) : ∃ N : Network (a + b), Merges a b N ∧ N.length = C a b :=
  ⟨batcher a b, batcher_merges a b, batcher_length a b⟩

end LTP.Closed
