module

public import LTP.Closed.Phi

@[expose] public section

/-!
# Theorem 7.1 (two rows): `M(2, n) ≥ ⌈3n/2⌉` for every `n`

The potential counts the active kinds of a staircase: weight `0`, `1` or `3/2` (here `0`, `2`, `3` over the
denominator `2`) according as none, one or both of the kinds `0, 1` are active. It is typed without residues
(`M = 1`), so the check of all pairs at `n = 6 = 1·(2·2+3) - 1` covers every `n` (`condPlain_all`), and `Phi_n = 3n/2`
follows from two values and `phi_step`.
-/

namespace LTP.Closed

/-- The plain pair check for an arbitrary weight function. -/
def checkPlainW (a b : Nat) (den : Int) (w : List Nat → Int) : Bool :=
  (allStairs a b).all (fun f => (allStairs a b).all (fun g => condOK den w f g))

theorem checkPlainW_sound {a b : Nat} {den : Int} {w : List Nat → Int} (h : checkPlainW a b den w = true) :
    CondPlain a b den w := by
  intro f g hf hg hc
  have h1 := List.all_eq_true.mp h f (mem_allStairs hf)
  have h2 := List.all_eq_true.mp h1 g (mem_allStairs hg)
  unfold condOK at h2
  rw [hc, Bool.false_or] at h2
  exact of_decide_eq_true h2

/-- The disjoint pair check for an arbitrary weight function. -/
def checkDisjointW (a b : Nat) (den : Int) (w : List Nat → Int) : Bool :=
  (allStairs a b).all (fun f => (allStairs a b).all (fun g => condOKd a b den w f g))

theorem checkDisjointW_sound {a b : Nat} {den : Int} {w : List Nat → Int} (h : checkDisjointW a b den w = true) :
    CondDisjoint a b den w := by
  intro f g hf hg hc hs
  have h1 := List.all_eq_true.mp h f (mem_allStairs hf)
  have h2 := List.all_eq_true.mp h1 g (mem_allStairs hg)
  unfold condOKd at h2
  rw [hc, hs, Bool.false_or, Bool.false_or] at h2
  exact of_decide_eq_true h2

namespace M2

/-- The activity potential of `M(2, n)`. -/
def T : Typed where
  M := 1
  spec := [.lt (.ent 1) (.ent 0), .lt (.ent 2) (.ent 1)]
  W := fun fs => match fs with
    | [x, y] => if x + y = 0 then 0 else if x + y = 1 then 2 else 3
    | _ => 0
  den := 2

theorem base : CondPlain 2 6 T.den (T.w 6) := checkPlainW_sound (by decide +kernel)

theorem cond (n : Nat) : CondPlain 2 n T.den (T.w n) :=
  condPlain_all T 2 6 (by decide) (by decide) base n (by simp [T, Nat.mod_one])

theorem phi_0 : phi 2 0 (T.w 0) = 0 := by decide +kernel
theorem phi_1 : phi 2 1 (T.w 1) = 3 := by decide +kernel
theorem phi_2 : phi 2 2 (T.w 2) = 6 := by decide +kernel
theorem phi_3 : phi 2 3 (T.w 3) = 9 := by decide +kernel

theorem phi_all (n : Nat) : phi 2 n (T.w n) = 3 * n := by
  induction n with
  | zero => exact phi_0
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact phi_1
      · exact phi_2
    · have hs := phi_step T 2 2 n (Nat.le_refl 2) h (by simp [T, Nat.mod_one])
      have hM : T.M = 1 := rfl
      rw [hM, phi_3, phi_2, ih] at hs
      omega

/-- Theorem 7.1: every network that merges `2` and `n` inputs has at least `⌈3n/2⌉` comparators. -/
theorem M2_lower (n : Nat) : ∀ N : Network (2 + n), Merges 2 n N → (3 * n + 1) / 2 ≤ N.length := by
  intro N hN
  have h := lower_bound_plain 2 n T.den (T.w n) (cond n) (by decide) N hN
  rw [phi_all n] at h
  have hd : T.den = 2 := rfl
  rw [hd] at h
  omega

end M2

end LTP.Closed
