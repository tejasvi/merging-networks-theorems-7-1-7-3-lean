module

public import LTP.Checker

@[expose] public section

/-!
# Lemma A (disjoint carried steps) and the disjoint lower bound

Up-steps of the grid: B-edges `(i, j) → (i, j+1)` (`i ≤ a`, `j < b`) and A-edges `(i, j) → (i+1, j)` (`i < a`,
`j ≤ b`). A channel carries an edge if it is 0 at the lower end and 1 at the upper end. In staircase terms
(`t_i` = least `j` with value 1): row `i` carries the B-edge `(i, t_i - 1) → (i, t_i)` iff `1 ≤ t_i ≤ b`, and the
A-edges `(i, j) → (i+1, j)` with `t_{i+1} ≤ j < t_i`, `j ≤ b`.

LEMMA A on the merging grid: along every edge the outputs of a network differ in exactly one channel. Here this
follows from two facts already proved: networks are monotone (the upper end is pointwise larger) and keep the
entry sum, which grows by exactly 1 along an edge. So two channels never carry the same edge, the two channels of a
comparator have no common carried step, and the certificate condition is needed only for incomparable pairs without a
common carried step (`CondDisjoint`), exactly the `--disjoint` mode of merge_cert_check_v3.py.
-/

namespace LTP

/-- `f` and `g` carry a common up-step: a row with equal entries in `1..b` (common B-edge), or some `i < a` with
`max(f_{i+1}, g_{i+1}) < min(f_i, g_i, b+1)` (common A-edge). -/
def commonStep (a b : Nat) (f g : List Nat) : Bool :=
  (List.range (a + 1)).any (fun i => f[i]! == g[i]! && decide (1 ≤ f[i]!) && decide (f[i]! ≤ b)) ||
  (List.range a).any (fun i => decide (max f[i+1]! g[i+1]! < min (min f[i]! g[i]!) (b + 1)))

/-- The disjoint certificate condition. -/
def CondDisjoint (a b : Nat) (den : Int) (w : List Nat → Int) : Prop :=
  ∀ f g, validStair a b f → validStair a b g → comparable f g = false → commonStep a b f g = false →
    w (pmin f g) + w (pmax f g) - w f - w g ≤ den

theorem stair_get (a b : Nat) (S : Nat → Nat → Nat → Nat) (k i : Nat) (hi : i < a + 1) :
    (stair a b S k)[i]! = zcount (fun j => S i j k) (b + 1) := by
  simp only [stair, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rfl

/-- For a monotone 0-1 function the zeros below `n` are exactly the `j < zcount f n`. -/
theorem zcount_spec {f : Nat → Nat} (hf : Mono01 f) : ∀ n j, j < n → (f j = 0 ↔ j < zcount f n) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    by_cases h0 : f n = 0
    · rw [zcount_all f (n + 1) (hf.zero_below h0)]
      exact ⟨fun _ => hj, fun _ => hf.zero_below h0 j hj⟩
    · have hz : zcount f (n + 1) = zcount f n := by simp [zcount, h0]
      rw [hz]
      by_cases hjn : j < n
      · exact ih j hjn
      · have hj' : j = n := by omega
        subst hj'
        have := zcount_le f j
        exact ⟨fun h => absurd h h0, fun h => by omega⟩

theorem rsum_mono {m : Nat} {F G : Nat → Int} (h : ∀ k, k < m → F k ≤ G k) : rsum m F ≤ rsum m G := by
  induction m with
  | zero => simp [rsum]
  | succ m ih =>
    rw [rsum_succ, rsum_succ]
    have := ih (fun k hk => h k (by omega))
    have := h m (by omega)
    omega

theorem rsum_two {m lo hi : Nat} (hlh : lo < hi) (hm : hi < m) {F G : Nat → Int}
    (h : ∀ k, k < m → F k ≤ G k) : rsum m F + (G lo - F lo) + (G hi - F hi) ≤ rsum m G := by
  let H : Nat → Int := fun k => if k = lo ∨ k = hi then G k else F k
  have hH := rsum_update2 hlh hm F H (fun k h1 h2 => by simp [H, h1, h2])
  have e1 : H lo = G lo := by simp [H]
  have e2 : H hi = G hi := by simp [H]
  rw [e1, e2] at hH
  have hle : rsum m H ≤ rsum m G := rsum_mono (fun k hk => by
    simp only [H]
    split
    · exact Int.le_refl _
    · exact h k hk)
  omega

/-- No two channels carry the same edge of the grid. -/
def EdgeOK (a b m : Nat) (S : Nat → Nat → Nat → Nat) : Prop :=
  ∀ i j i' j', i ≤ i' → j ≤ j' → i' ≤ a → j' ≤ b → i' + j' = i + j + 1 →
    ∀ lo hi, lo < hi → hi < m → ¬ (S i j lo = 0 ∧ S i' j' lo = 1 ∧ S i j hi = 0 ∧ S i' j' hi = 1)

/-- Lemma A on the grid: monotonicity and the entry sum. -/
theorem edgeOK_eval (a b : Nat) (N : Network (a + b)) :
    EdgeOK a b (a + b) (fun i j => N.eval (u a b i j)) := by
  intro i j i' j' hi hj hi' hj' hs lo hi_ hlh hm ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have hmono := N.eval_mono (u_mono (a := a) (b := b) hi hj)
  have s1 := rsum_eval N (u a b i j)
  have s2 := rsum_eval N (u a b i' j')
  rw [rsum_u a b i j (by omega) (by omega)] at s1
  rw [rsum_u a b i' j' hi' hj'] at s2
  have key := rsum_two hlh hm (F := fun k => (N.eval (u a b i j) k : Int))
    (G := fun k => (N.eval (u a b i' j') k : Int)) (fun k _ => by exact_mod_cast hmono k)
  rw [s1, s2, h1, h2, h3, h4] at key
  omega

/-- The two channels `lo < hi` of a monotone state without doubly carried edges share no carried step. -/
theorem no_common_step_of {a b m : Nat} {S : Nat → Nat → Nat → Nat} (hS : MonoState S) (hE : EdgeOK a b m S)
    {lo hi : Nat} (hlh : lo < hi) (hm : hi < m) : commonStep a b (stair a b S lo) (stair a b S hi) = false := by
  have val0 : ∀ i k j, j ≤ b → j < zcount (fun j => S i j k) (b + 1) → S i j k = 0 := fun i k j hj h =>
    (zcount_spec (mono01_row hS i k) (b + 1) j (by omega)).mpr h
  have val1 : ∀ i k j, j ≤ b → ¬ j < zcount (fun j => S i j k) (b + 1) → S i j k = 1 := fun i k j hj h => by
    have h01 := hS.1 i j k
    have : S i j k ≠ 0 := fun h0 => h ((zcount_spec (mono01_row hS i k) (b + 1) j (by omega)).mp h0)
    omega
  rw [Bool.eq_false_iff]
  intro hc
  unfold commonStep at hc
  rcases Bool.or_eq_true_iff.mp hc with hB | hA
  · obtain ⟨i, hmem, hb⟩ := List.any_eq_true.mp hB
    have hi' := List.mem_range.mp hmem
    rw [stair_get a b S lo i hi', stair_get a b S hi i hi'] at hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    obtain ⟨⟨heq, h1⟩, h2⟩ := hb
    exact hE i (zcount (fun j => S i j lo) (b + 1) - 1) i (zcount (fun j => S i j lo) (b + 1))
      (Nat.le_refl i) (by omega) (by omega) h2 (by omega) lo hi hlh hm
      ⟨val0 i lo _ (by omega) (by omega), val1 i lo _ h2 (by omega),
       val0 i hi _ (by omega) (by omega), val1 i hi _ h2 (by omega)⟩
  · obtain ⟨i, hmem, ha⟩ := List.any_eq_true.mp hA
    have hi' := List.mem_range.mp hmem
    rw [stair_get a b S lo i (by omega), stair_get a b S hi i (by omega),
      stair_get a b S lo (i + 1) (by omega), stair_get a b S hi (i + 1) (by omega)] at ha
    simp only [decide_eq_true_eq] at ha
    exact hE i (max (zcount (fun j => S (i + 1) j lo) (b + 1)) (zcount (fun j => S (i + 1) j hi) (b + 1)))
      (i + 1) (max (zcount (fun j => S (i + 1) j lo) (b + 1)) (zcount (fun j => S (i + 1) j hi) (b + 1)))
      (Nat.le_succ i) (Nat.le_refl _) (by omega) (by omega) (by omega) lo hi hlh hm
      ⟨val0 i lo _ (by omega) (by omega), val1 (i + 1) lo _ (by omega) (by omega),
       val0 i hi _ (by omega) (by omega), val1 (i + 1) hi _ (by omega) (by omega)⟩

/-- Lemma A, the consequence used by the soundness proof. -/
theorem no_common_step (a b : Nat) (N : Network (a + b)) (c : Comparator (a + b)) :
    commonStep a b (stair a b (fun i j => N.eval (u a b i j)) c.lo)
      (stair a b (fun i j => N.eval (u a b i j)) c.hi) = false :=
  no_common_step_of ⟨fun i j k => N.eval_le_one (u_le_one a b i j) k,
    fun _ _ _ _ k hi hj => N.eval_mono (u_mono hi hj) k⟩ (edgeOK_eval a b N) c.lt c.bound

/-- Soundness over a network run after a prefix `P`, starting from the grid. -/
theorem pot_network_disjoint (a b : Nat) (den : Int) (w : List Nat → Int) (hw : CondDisjoint a b den w)
    (hden : 0 ≤ den) : ∀ (N P : Network (a + b)),
      pot a b (a + b) w (fun i j => N.eval (P.eval (u a b i j))) -
        pot a b (a + b) w (fun i j => P.eval (u a b i j)) ≤ den * N.length := by
  intro N
  induction N with
  | nil => intro P; simp
  | cons c N ih =>
    intro P
    have hS : MonoState (fun i j => P.eval (u a b i j)) := ⟨fun i j k => P.eval_le_one (u_le_one a b i j) k,
      fun _ _ _ _ k hi hj => P.eval_mono (u_mono hi hj) k⟩
    have h1 := ih (P ++ [c])
    have hP : ∀ v, Network.eval (P ++ [c]) v = c.apply (P.eval v) := fun v => by
      rw [Network.eval_append]; rfl
    simp only [hP] at h1
    have hstep := pot_apply a b w c hS
    have hv1 := stair_valid (a := a) (b := b) hS c.lo
    have hv2 := stair_valid (a := a) (b := b) hS c.hi
    have hpair : w (pmin (stair a b (fun i j => P.eval (u a b i j)) c.lo)
          (stair a b (fun i j => P.eval (u a b i j)) c.hi)) +
        w (pmax (stair a b (fun i j => P.eval (u a b i j)) c.lo)
          (stair a b (fun i j => P.eval (u a b i j)) c.hi)) -
        w (stair a b (fun i j => P.eval (u a b i j)) c.lo) -
        w (stair a b (fun i j => P.eval (u a b i j)) c.hi) ≤ den := by
      by_cases hc : comparable (stair a b (fun i j => P.eval (u a b i j)) c.lo)
          (stair a b (fun i j => P.eval (u a b i j)) c.hi) = true
      · rw [pair_term_comparable w (by rw [hv1.1, hv2.1]) hc]; exact hden
      · exact hw _ _ hv1 hv2 (by simpa using hc) (no_common_step a b P c)
    have e : (fun i j => Network.eval (c :: N) (P.eval (u a b i j))) =
        (fun i j => Network.eval N (c.apply (P.eval (u a b i j)))) := rfl
    have hlen : (((c :: N).length : Nat) : Int) = (N.length : Int) + 1 := by simp
    rw [e, hlen, Int.mul_add, Int.mul_one]
    generalize den * (N.length : Int) = X at *
    omega

/-- THE LOWER BOUND (disjoint LTP, Lemma A): `Φ ≤ den * size` for every merging network. -/
theorem lower_bound_disjoint (a b : Nat) (den : Int) (w : List Nat → Int) (hw : CondDisjoint a b den w)
    (hden : 0 ≤ den) (N : Network (a + b)) (hN : Merges a b N) : phi a b w ≤ den * N.length := by
  have h := pot_network_disjoint a b den w hw hden N []
  simp only [Network.eval_nil] at h
  rw [pot_merges a b w N hN] at h
  unfold phi
  exact h

def condOKd (a b : Nat) (den : Int) (w : List Nat → Int) (f g : List Nat) : Bool :=
  comparable f g || commonStep a b f g || decide (w (pmin f g) + w (pmax f g) - w f - w g ≤ den)

def checkDisjoint (a b : Nat) (den : Int) (wt : Array Int) : Bool :=
  (allStairs a b).all (fun f => (allStairs a b).all (fun g => condOKd a b den (wfun b wt) f g))

theorem checkDisjoint_sound {a b : Nat} {den : Int} {wt : Array Int} (h : checkDisjoint a b den wt = true) :
    CondDisjoint a b den (wfun b wt) := by
  intro f g hf hg hc hs
  have h1 := List.all_eq_true.mp h f (mem_allStairs hf)
  have h2 := List.all_eq_true.mp h1 g (mem_allStairs hg)
  unfold condOKd at h2
  rw [hc, hs, Bool.false_or, Bool.false_or] at h2
  exact of_decide_eq_true h2

end LTP
