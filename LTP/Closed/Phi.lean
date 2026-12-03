module

public import LTP.Closed.Typed

@[expose] public section

/-!
# `Phi` of a typed potential is affine in `n` (Lemma 3.6 of the paper, part (ii))

The input and output staircases of `M(m, n)` are written out explicitly (`Ost`, `Ast`, `Bst`). Under the size change
`n ↦ n + M`, every output and input keeps its features (a monotone shift of the values maps one onto the other), except
that one full residue cycle of interior outputs and of `B`-inputs is added. So `Phi_{n+M} - Phi_n` does not depend on
`n` within a residue class (`phi_step`).
-/

namespace LTP.Closed

/-! ## Sums -/

theorem rsum_congr {N : Nat} {F G : Nat → Int} (h : ∀ i, i < N → F i = G i) : rsum N F = rsum N G := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rsum_succ, rsum_succ, ih (fun i hi => h i (by omega)), h N (by omega)]

theorem rsum_add (a b : Nat) (F : Nat → Int) : rsum (a + b) F = rsum a F + rsum b (fun i => F (a + i)) := by
  induction b with
  | zero => simp [rsum]
  | succ b ih => rw [← Nat.add_assoc, rsum_succ, ih, rsum_succ]; omega

theorem rsum_succ_left (N : Nat) (F : Nat → Int) : rsum (N + 1) F = F 0 + rsum N (fun i => F (i + 1)) := by
  induction N with
  | zero => simp [rsum]
  | succ N ih =>
    rw [rsum_succ (N + 1) F, ih, rsum_succ N (fun i => F (i + 1))]
    omega

theorem rsum_rev : ∀ (N : Nat) (F : Nat → Int), rsum N (fun k => F (N - k)) = rsum N (fun i => F (i + 1))
  | 0, _ => rfl
  | N + 1, F => by
    rw [rsum_succ, rsum_succ_left, Nat.zero_add]
    have h := rsum_rev N (fun y => F (y + 1))
    have e : rsum N (fun k => F (N + 1 - k)) = rsum N (fun k => F (N - k + 1)) :=
      rsum_congr (fun k hk => by congr 1; omega)
    rw [e, h, show N + 1 - N = 1 by omega]
    omega

theorem rsum_sub (N : Nat) (F G : Nat → Int) : rsum N (fun i => F i - G i) = rsum N F - rsum N G := by
  induction N with
  | zero => simp [rsum]
  | succ N ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; omega

/-! ## Explicit staircases -/

/-- The output staircase with `x = m + n - r` (`T_r` of the paper). -/
def Ost (m n x : Nat) : List Nat := (List.range (m + 1)).map (fun i => min (n + 1) (x - i))
/-- The input staircase of channel `c < m` (chain `A`). -/
def Ast (m n c : Nat) : List Nat := (List.range (m + 1)).map (fun i => if m ≤ c + i then 0 else n + 1)
/-- The input staircase with value `v` (chain `B`). -/
def Bst (m v : Nat) : List Nat := List.replicate (m + 1) v

theorem zcount_thr (T : Nat) : ∀ L, zcount (fun j => if T ≤ j then 1 else 0) L = min L T
  | 0 => by simp [zcount]
  | L + 1 => by
    simp only [zcount]
    rw [zcount_thr T L]
    split <;> split <;> omega

theorem zcount_const (v L : Nat) : zcount (fun _ => v) L = if v = 0 then L else 0 := by
  induction L with
  | zero => simp [zcount]
  | succ L ih => simp only [zcount]; rw [ih]; split <;> omega

theorem Tstair_eq (m n k : Nat) : Tstair m n (m + n) k = Ost m n (m + n - k) := by
  unfold Tstair Ost
  apply List.map_congr_left
  intro i _
  unfold zeros
  have e : (fun j => if m + n ≤ i + j + k then 1 else 0) = (fun j => if m + n - k - i ≤ j then 1 else 0) := by
    funext j
    by_cases h : m + n ≤ i + j + k
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [e, zcount_thr]

theorem stair_u_A (m n c : Nat) (hc : c < m) : stair m n (fun i j => u m n i j) c = Ast m n c := by
  unfold stair Ast
  apply List.map_congr_left
  intro i _
  unfold zeros
  have e : (fun j => u m n i j c) = (fun _ => if m ≤ c + i then 1 else 0) := by
    funext j; unfold u; rw [ite_eq_left hc]
  rw [e, zcount_const]
  split <;> split <;> omega

theorem stair_u_B (m n s : Nat) (hs : s < n) : stair m n (fun i j => u m n i j) (m + s) = Bst m (n - s) := by
  unfold stair Bst
  rw [List.map_congr_left (g := fun _ => n - s), List.map_const', List.length_range]
  intro i _
  unfold zeros
  have e : (fun j => u m n i j (m + s)) = (fun j => if n - s ≤ j then 1 else 0) := by
    funext j
    unfold u
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases h : m + n ≤ m + s + j
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [e, zcount_thr]
  omega

/-- `Phi` with the staircases written out. -/
def PhiX (m n : Nat) (w : List Nat → Int) : Int :=
  rsum (n + m) (fun i => w (Ost m n (i + 1))) - rsum m (fun c => w (Ast m n c)) - rsum n (fun i => w (Bst m (i + 1)))

theorem phi_eq (m n : Nat) (w : List Nat → Int) : phi m n w = PhiX m n w := by
  unfold phi pot PhiX
  have h1 : ((List.range (m + n)).map (fun k => w (Tstair m n (m + n) k))).sum = rsum (n + m) (fun i => w (Ost m n (i + 1))) := by
    show rsum (m + n) (fun k => w (Tstair m n (m + n) k)) = _
    have e1 : rsum (m + n) (fun k => w (Tstair m n (m + n) k)) = rsum (m + n) (fun k => w (Ost m n (m + n - k))) :=
      rsum_congr (fun k _ => by rw [Tstair_eq])
    have e2 := rsum_rev (m + n) (fun y => w (Ost m n y))
    rw [e1, e2, Nat.add_comm m n]
  have h2 : ((List.range (m + n)).map (fun k => w (stair m n (fun i j => u m n i j) k))).sum =
      rsum m (fun c => w (Ast m n c)) + rsum n (fun i => w (Bst m (i + 1))) := by
    show rsum (m + n) (fun k => w (stair m n (fun i j => u m n i j) k)) = _
    rw [rsum_add]
    congr 1
    · exact rsum_congr (fun c hc => by rw [stair_u_A m n c hc])
    · have e1 : rsum n (fun s => w (stair m n (fun i j => u m n i j) (m + s))) = rsum n (fun s => w (Bst m (n - s))) :=
        rsum_congr (fun s hs => by rw [stair_u_B m n s hs])
      have e2 := rsum_rev n (fun v => w (Bst m v))
      rw [e1, e2]
  rw [h1, h2]
  omega

/-! ## Shifting values -/

/-- Add `D` to every value `≥ L`. -/
def shiftUp (L D : Nat) (y : Nat) : Nat := if y < L then y else y + D

theorem faithful_shiftUp {M n L D : Nat} (V : List Nat) (hL0 : 0 < L) (hLn : L ≤ n + 1) (hD : D % M = 0) :
    Faithful M n (n + D) (shiftUp L D) V := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; unfold shiftUp; split <;> split <;> omega
  · unfold shiftUp; rw [ite_eq_left hL0]
  · unfold shiftUp; rw [ite_eq_right (by omega)]; omega
  · intro x _ y _ h; unfold shiftUp; split <;> split <;> omega
  · intro x _
    unfold shiftUp
    split
    · rfl
    · rw [Nat.add_mod, hD, Nat.add_zero, Nat.mod_mod]

/-- A typed potential does not see a shift of the values that keeps residues. -/
theorem w_shiftUp (T : Typed) {n L D : Nat} (t : List Nat) (hL0 : 0 < L) (hLn : L ≤ n + 1) (hD : D % T.M = 0) :
    T.w (n + D) (t.map (shiftUp L D)) = T.w n t := by
  have hc := faithful_shiftUp (M := T.M) (0 :: (n + 1) :: t) hL0 hLn hD
  unfold Typed.w
  rw [feats_map hc (by simp) (by simp) (fun x hx => by simp [hx])]

theorem Ost_expand (m n D x : Nat) (hx : x ≤ n) : Ost m (n + D) x = (Ost m n x).map (shiftUp (n + 1) D) := by
  unfold Ost
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, shiftUp]
  rw [ite_eq_left (by omega)]
  omega

theorem Ost_top (m n D d : Nat) (hd : d < m) (hn : m ≤ n) :
    Ost m (n + D) (n + D + 1 + d) = (Ost m n (n + 1 + d)).map (shiftUp (n + 1 + d - m) D) := by
  unfold Ost
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [Function.comp, shiftUp]
  rw [ite_eq_right (by omega)]
  omega

theorem Ast_expand (m n D c : Nat) : Ast m (n + D) c = (Ast m n c).map (shiftUp (n + 1) D) := by
  unfold Ast
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, shiftUp]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]; omega

theorem Bst_shift (m v L D : Nat) : (Bst m v).map (shiftUp L D) = Bst m (shiftUp L D v) := by
  unfold Bst
  rw [List.map_replicate]

theorem Ost_new (m n₁ M D j : Nat) (hj : j < M) (hn : m ≤ n₁) :
    Ost m (n₁ + M + D) (n₁ + 1 + j + D) = (Ost m (n₁ + M) (n₁ + 1 + j)).map (shiftUp (n₁ + 1 + j - m) D) := by
  unfold Ost
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [Function.comp, shiftUp]
  rw [ite_eq_right (by omega)]
  omega

/-! ## The step -/

/-- `Phi_{n+M} - Phi_n` as the added residue cycle. -/
theorem phiX_step (T : Typed) (m n : Nat) (hn : m ≤ n) :
    PhiX m (n + T.M) (T.w (n + T.M)) - PhiX m n (T.w n) =
      rsum T.M (fun j => T.w (n + T.M) (Ost m (n + T.M) (n + j + 1))) -
        rsum T.M (fun j => T.w (n + T.M) (Bst m (n + j + 1))) := by
  have hM0 : T.M % T.M = 0 := Nat.mod_self _
  unfold PhiX
  -- outputs at n + M: the first n, then M new ones, then the m top ones
  have eo : rsum (n + T.M + m) (fun i => T.w (n + T.M) (Ost m (n + T.M) (i + 1))) =
      rsum n (fun i => T.w n (Ost m n (i + 1))) +
        rsum T.M (fun j => T.w (n + T.M) (Ost m (n + T.M) (n + j + 1))) +
          rsum m (fun d => T.w n (Ost m n (n + 1 + d))) := by
    rw [rsum_add, rsum_add]
    congr 1
    congr 1
    · apply rsum_congr
      intro i hi
      rw [Ost_expand m n T.M (i + 1) (by omega), w_shiftUp T _ (by omega) (by omega) hM0]
    · apply rsum_congr
      intro d hd
      rw [show n + T.M + d + 1 = n + T.M + 1 + d by omega, Ost_top m n T.M d hd hn,
        w_shiftUp T _ (by omega) (by omega) hM0]
  have eo' : rsum (n + m) (fun i => T.w n (Ost m n (i + 1))) =
      rsum n (fun i => T.w n (Ost m n (i + 1))) + rsum m (fun d => T.w n (Ost m n (n + 1 + d))) := by
    rw [rsum_add]
    congr 1
    apply rsum_congr
    intro d _
    rw [show n + d + 1 = n + 1 + d by omega]
  have ea : rsum m (fun c => T.w (n + T.M) (Ast m (n + T.M) c)) = rsum m (fun c => T.w n (Ast m n c)) := by
    apply rsum_congr
    intro c _
    rw [Ast_expand, w_shiftUp T _ (by omega) (by omega) hM0]
  have eb : rsum (n + T.M) (fun i => T.w (n + T.M) (Bst m (i + 1))) =
      rsum n (fun i => T.w n (Bst m (i + 1))) + rsum T.M (fun j => T.w (n + T.M) (Bst m (n + j + 1))) := by
    rw [rsum_add]
    congr 1
    apply rsum_congr
    intro i hi
    have e1 : Bst m (i + 1) = (Bst m (i + 1)).map (shiftUp (n + 1) T.M) := by
      rw [Bst_shift]; unfold shiftUp; rw [ite_eq_left (by omega)]
    conv => lhs; rw [e1]
    rw [w_shiftUp T _ (by omega) (by omega) hM0]
  rw [eo, eo', ea, eb]
  omega

/-- Lemma 3.6 (ii): within a residue class of `n` mod `M` and for `n ≥ m`, `Phi_{n+M} - Phi_n` is constant. -/
theorem phi_step (T : Typed) (m n₁ n : Nat) (hn₁ : m ≤ n₁) (hn : n₁ ≤ n) (hres : n % T.M = n₁ % T.M) :
    phi m (n + T.M) (T.w (n + T.M)) - phi m n (T.w n) =
      phi m (n₁ + T.M) (T.w (n₁ + T.M)) - phi m n₁ (T.w n₁) := by
  rw [phi_eq, phi_eq, phi_eq, phi_eq, phiX_step T m n (by omega), phiX_step T m n₁ hn₁]
  have hD : (n - n₁) % T.M = 0 := Nat.sub_mod_eq_zero_of_mod_eq hres
  have e : n = n₁ + (n - n₁) := by omega
  congr 1
  · apply rsum_congr
    intro j hj
    have h1 := Ost_new m n₁ T.M (n - n₁) j hj hn₁
    rw [show n₁ + T.M + (n - n₁) = n + T.M by omega, show n₁ + 1 + j + (n - n₁) = n + j + 1 by omega] at h1
    rw [h1, show n + T.M = (n₁ + T.M) + (n - n₁) by omega,
      w_shiftUp T _ (by omega) (by omega) hD]
    rw [show n₁ + 1 + j = n₁ + j + 1 by omega]
  · apply rsum_congr
    intro j hj
    have h1 : Bst m (n + j + 1) = (Bst m (n₁ + j + 1)).map (shiftUp (n₁ + 1) (n - n₁)) := by
      rw [Bst_shift]; unfold shiftUp; rw [ite_eq_right (by omega)]; congr 1; omega
    rw [h1, show n + T.M = (n₁ + T.M) + (n - n₁) by omega, w_shiftUp T _ (by omega) (by omega) hD]

end LTP.Closed
