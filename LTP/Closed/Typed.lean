module

public import LTP.Disjoint
public import LTP.ZeroOne

@[expose] public section

/-!
# Typed potentials on staircases (Lemma 3.6 of the paper, part (i))

A typed potential at size `n` looks at a staircase only through finitely many features: order relations among its
entries, the value `0` and the value `n+1`, and residues of these points mod `M`. A monotone map `c` of the values
that is strictly increasing on the values in play, sends `0 ↦ 0` and `n+1 ↦ n'+1`, and keeps residues mod `M`, maps
a pair of staircases at size `n` to a pair at size `n'` with the same features for both staircases, their pointwise
minimum and maximum, and the same comparability and common steps (`transfer`). Expanding the top gap and removing `M`
unused consecutive values give such maps; so one check at the size `N0 = M(2m+3) - 1` covers every size `n` with
`n ≡ N0 (mod M)` (`condPlain_all`, `condDisjoint_all`).
-/

namespace LTP.Closed

/-- The points of a staircase picture at size `n`: entry `k`, the value `0`, the value `n+1`. -/
inductive Pt where
  | ent (k : Nat)
  | zero
  | top

def Pt.val (n : Nat) (t : List Nat) : Pt → Nat
  | .ent k => t[k]!
  | .zero => 0
  | .top => n + 1

/-- A feature: an order relation between two points, or the residue of a point mod `M`. -/
inductive Atom where
  | lt (p q : Pt)
  | eq (p q : Pt)
  | res (p : Pt)

def Atom.eval (M n : Nat) (t : List Nat) : Atom → Nat
  | .lt p q => if p.val n t < q.val n t then 1 else 0
  | .eq p q => if p.val n t = q.val n t then 1 else 0
  | .res p => p.val n t % M

/-- A typed potential: residues mod `M`, the features `spec`, the weight `W` of a feature vector, the denominator. -/
structure Typed where
  M : Nat
  spec : List Atom
  W : List Nat → Int
  den : Int

def feats (M : Nat) (spec : List Atom) (n : Nat) (t : List Nat) : List Nat := spec.map (Atom.eval M n t)

/-- The potential at size `n`. -/
def Typed.w (T : Typed) (n : Nat) (t : List Nat) : Int := T.W (feats T.M T.spec n t)

/-! ## Maps of values -/

/-- `c` changes the size from `n` to `n'` faithfully on the values `V`. -/
structure Faithful (M n n' : Nat) (c : Nat → Nat) (V : List Nat) : Prop where
  mono : ∀ x y, x ≤ y → c x ≤ c y
  zero : c 0 = 0
  top : c (n + 1) = n' + 1
  strict : ∀ x ∈ V, ∀ y ∈ V, x < y → c x < c y
  res : ∀ x ∈ V, c x % M = x % M

theorem map_getElem! (c : Nat → Nat) (h0 : c 0 = 0) : ∀ (t : List Nat) (k : Nat), (t.map c)[k]! = c t[k]!
  | [], k => by simp [h0]
  | x :: t, 0 => by simp
  | x :: t, k + 1 => by
    simp only [List.map_cons, List.getElem!_cons_succ]
    exact map_getElem! c h0 t k

theorem getElem!_mem_or (t : List Nat) (k : Nat) : t[k]! ∈ t ∨ t[k]! = 0 := by
  induction t generalizing k with
  | nil => right; simp
  | cons x t ih =>
    cases k with
    | zero => left; simp
    | succ k =>
      rw [List.getElem!_cons_succ]
      rcases ih k with h | h
      · left; exact List.mem_cons_of_mem x h
      · right; exact h

section faithful
variable {M n n' : Nat} {c : Nat → Nat} {V : List Nat}

theorem Faithful.lt_iff (hc : Faithful M n n' c V) {x y : Nat} (hx : x ∈ V) (hy : y ∈ V) : c x < c y ↔ x < y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have := hc.mono y x (by omega)
    omega
  · exact hc.strict x hx y hy

theorem Faithful.le_iff (hc : Faithful M n n' c V) {x y : Nat} (hx : x ∈ V) (hy : y ∈ V) : c x ≤ c y ↔ x ≤ y := by
  have := hc.lt_iff hy hx
  constructor
  · intro h; apply Classical.byContradiction; intro hn; have := this.mpr (by omega); omega
  · intro h; exact hc.mono x y h

theorem Faithful.eq_iff (hc : Faithful M n n' c V) {x y : Nat} (hx : x ∈ V) (hy : y ∈ V) : c x = c y ↔ x = y := by
  have h1 := hc.le_iff hx hy
  have h2 := hc.le_iff hy hx
  constructor
  · intro h; have := h1.mp (by omega); have := h2.mp (by omega); omega
  · intro h; rw [h]

/-- The values of the points of `t`, if every entry of `t` is in `V`, `0 ∈ V` and `n+1 ∈ V`. -/
theorem val_mem (h0 : 0 ∈ V) (hn : n + 1 ∈ V) {t : List Nat} (ht : ∀ x ∈ t, x ∈ V) : ∀ p : Pt, p.val n t ∈ V
  | .ent k => by
    show t[k]! ∈ V
    rcases getElem!_mem_or t k with h | h
    · exact ht _ h
    · rw [h]; exact h0
  | .zero => h0
  | .top => hn

theorem val_map (hc : Faithful M n n' c V) (t : List Nat) : ∀ p : Pt, p.val n' (t.map c) = c (p.val n t)
  | .ent k => map_getElem! c hc.zero t k
  | .zero => hc.zero.symm
  | .top => hc.top.symm

theorem eval_map (hc : Faithful M n n' c V) (h0 : 0 ∈ V) (hn : n + 1 ∈ V) {t : List Nat} (ht : ∀ x ∈ t, x ∈ V) :
    ∀ a : Atom, a.eval M n' (t.map c) = a.eval M n t
  | .lt p q => by
    simp only [Atom.eval, val_map hc t p, val_map hc t q]
    have e := hc.lt_iff (val_mem h0 hn ht p) (val_mem h0 hn ht q)
    by_cases h : p.val n t < q.val n t
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]
  | .eq p q => by
    simp only [Atom.eval, val_map hc t p, val_map hc t q]
    have e := hc.eq_iff (val_mem h0 hn ht p) (val_mem h0 hn ht q)
    by_cases h : p.val n t = q.val n t
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]
  | .res p => by
    simp only [Atom.eval, val_map hc t p]
    exact hc.res _ (val_mem h0 hn ht p)

theorem feats_map (hc : Faithful M n n' c V) (h0 : 0 ∈ V) (hn : n + 1 ∈ V) {t : List Nat} (ht : ∀ x ∈ t, x ∈ V)
    (spec : List Atom) : feats M spec n' (t.map c) = feats M spec n t := by
  unfold feats
  apply List.map_congr_left
  intro a _
  exact eval_map hc h0 hn ht a

end faithful

/-! ## Staircases under a map -/

theorem pmin_map {c : Nat → Nat} (hm : Monotone' c) : ∀ f g : List Nat, pmin (f.map c) (g.map c) = (pmin f g).map c
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: f, y :: g => by
    simp only [pmin, List.map_cons, List.zipWith_cons_cons, (mono_min hm x y).symm]
    exact congrArg _ (pmin_map hm f g)

theorem pmax_map {c : Nat → Nat} (hm : Monotone' c) : ∀ f g : List Nat, pmax (f.map c) (g.map c) = (pmax f g).map c
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: f, y :: g => by
    simp only [pmax, List.map_cons, List.zipWith_cons_cons, (mono_max hm x y).symm]
    exact congrArg _ (pmax_map hm f g)

theorem mem_pmin {V : List Nat} : ∀ {f g : List Nat}, (∀ x ∈ f, x ∈ V) → (∀ x ∈ g, x ∈ V) → ∀ x ∈ pmin f g, x ∈ V
  | [], _, _, _ => by simp [pmin]
  | _ :: _, [], _, _ => by simp [pmin]
  | a :: f, b :: g, hf, hg => by
    intro x hx
    simp only [pmin, List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]
      rcases Nat.le_total a b with h | h
      · rw [Nat.min_eq_left h]; exact hf a (by simp)
      · rw [Nat.min_eq_right h]; exact hg b (by simp)
    · exact mem_pmin (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy])) x hx

theorem mem_pmax {V : List Nat} : ∀ {f g : List Nat}, (∀ x ∈ f, x ∈ V) → (∀ x ∈ g, x ∈ V) → ∀ x ∈ pmax f g, x ∈ V
  | [], _, _, _ => by simp [pmax]
  | _ :: _, [], _, _ => by simp [pmax]
  | a :: f, b :: g, hf, hg => by
    intro x hx
    simp only [pmax, List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]
      rcases Nat.le_total a b with h | h
      · rw [Nat.max_eq_right h]; exact hg b (by simp)
      · rw [Nat.max_eq_left h]; exact hf a (by simp)
    · exact mem_pmax (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy])) x hx

theorem sle_map {M n n' : Nat} {c : Nat → Nat} {V : List Nat} (hc : Faithful M n n' c V) :
    ∀ {f g : List Nat}, (∀ x ∈ f, x ∈ V) → (∀ x ∈ g, x ∈ V) → sle (f.map c) (g.map c) = sle f g
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: f, b :: g, hf, hg => by
    have ih := sle_map hc (f := f) (g := g) (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy]))
    unfold sle at ih ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, List.all_cons]
    have e : decide (c a ≤ c b) = decide (a ≤ b) := decide_eq_decide.mpr (hc.le_iff (hf a (by simp)) (hg b (by simp)))
    rw [ih, e]

theorem comparable_map {M n n' : Nat} {c : Nat → Nat} {V : List Nat} (hc : Faithful M n n' c V) {f g : List Nat}
    (hf : ∀ x ∈ f, x ∈ V) (hg : ∀ x ∈ g, x ∈ V) : comparable (f.map c) (g.map c) = comparable f g := by
  unfold comparable
  rw [sle_map hc hf hg, sle_map hc hg hf]

theorem commonStep_map {M n n' m : Nat} {c : Nat → Nat} {V : List Nat} (hc : Faithful M n n' c V)
    (h0 : 0 ∈ V) (hn : n + 1 ∈ V) {f g : List Nat} (hf : ∀ x ∈ f, x ∈ V) (hg : ∀ x ∈ g, x ∈ V) :
    commonStep m n' (f.map c) (g.map c) = commonStep m n f g := by
  have hm : Monotone' c := hc.mono
  have mf : ∀ k, f[k]! ∈ V := fun k => val_mem h0 hn hf (.ent k)
  have mg : ∀ k, g[k]! ∈ V := fun k => val_mem h0 hn hg (.ent k)
  have h1 : 1 = c 0 + 1 := by rw [hc.zero]
  unfold commonStep
  congr 1
  · apply List.any_congr rfl
    intro i
    simp only [map_getElem! c hc.zero]
    have e1 : (c f[i]! == c g[i]!) = (f[i]! == g[i]!) := by
      have := hc.eq_iff (mf i) (mg i)
      by_cases h : f[i]! = g[i]!
      · rw [h]; simp
      · have h' : c f[i]! ≠ c g[i]! := fun e => h (this.mp e)
        rw [beq_false_of_ne h, beq_false_of_ne h']
    have e2 : decide (1 ≤ c f[i]!) = decide (1 ≤ f[i]!) := by
      have := hc.lt_iff h0 (mf i)
      rw [hc.zero] at this
      by_cases h : 1 ≤ f[i]!
      · rw [decide_eq_true h, decide_eq_true (by have := this.mpr (by omega); omega)]
      · rw [decide_eq_false h, decide_eq_false (by intro h'; have := this.mp (by omega); omega)]
    have e3 : decide (c f[i]! ≤ n') = decide (f[i]! ≤ n) := by
      have := hc.lt_iff (mf i) hn
      rw [hc.top] at this
      by_cases h : f[i]! ≤ n
      · rw [decide_eq_true h, decide_eq_true (by have := this.mpr (by omega); omega)]
      · rw [decide_eq_false h, decide_eq_false (by intro h'; have := this.mp (by omega); omega)]
    rw [e1, e2, e3]
  · apply List.any_congr rfl
    intro i
    simp only [map_getElem! c hc.zero]
    rw [(mono_max hm _ _).symm, (mono_min hm _ _).symm, ← hc.top, (mono_min hm _ _).symm]
    have hmax : max f[i+1]! g[i+1]! ∈ V := by
      rcases Nat.le_total f[i+1]! g[i+1]! with h | h
      · rw [Nat.max_eq_right h]; exact mg _
      · rw [Nat.max_eq_left h]; exact mf _
    have hmin : min (min f[i]! g[i]!) (n + 1) ∈ V := by
      rcases Nat.le_total (min f[i]! g[i]!) (n + 1) with h | h
      · rw [Nat.min_eq_left h]
        rcases Nat.le_total f[i]! g[i]! with h' | h'
        · rw [Nat.min_eq_left h']; exact mf _
        · rw [Nat.min_eq_right h']; exact mg _
      · rw [Nat.min_eq_right h]; exact hn
    rw [decide_eq_decide.mpr (hc.lt_iff hmax hmin)]

theorem validStair_map {M n n' m : Nat} {c : Nat → Nat} {V : List Nat} (hc : Faithful M n n' c V) {f : List Nat}
    (hf : validStair m n f) : validStair m n' (f.map c) := by
  obtain ⟨hl, hb, hd⟩ := hf
  refine ⟨by rw [List.length_map]; exact hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hc.mono y (n + 1) (hb y hy)
    rw [hc.top] at this
    exact this
  · intro i hi
    rw [List.length_map] at hi
    rw [map_getElem! c hc.zero, map_getElem! c hc.zero]
    exact hc.mono _ _ (hd i hi)

/-- The values in play for a pair at size `n`. -/
def vals (n : Nat) (f g : List Nat) : List Nat := 0 :: (n + 1) :: (f ++ g)

/-- The transfer lemma: a faithful map keeps validity, comparability, common steps and the defect of a typed
potential. -/
theorem transfer (T : Typed) {m n n' : Nat} {c : Nat → Nat} {f g : List Nat}
    (hc : Faithful T.M n n' c (vals n f g)) (hf : validStair m n f) (hg : validStair m n g) :
    validStair m n' (f.map c) ∧ validStair m n' (g.map c) ∧
      comparable (f.map c) (g.map c) = comparable f g ∧
      commonStep m n' (f.map c) (g.map c) = commonStep m n f g ∧
      T.w n' (pmin (f.map c) (g.map c)) + T.w n' (pmax (f.map c) (g.map c)) - T.w n' (f.map c) - T.w n' (g.map c) =
        T.w n (pmin f g) + T.w n (pmax f g) - T.w n f - T.w n g := by
  have h0 : 0 ∈ vals n f g := by simp [vals]
  have hn : n + 1 ∈ vals n f g := by simp [vals]
  have mf : ∀ x ∈ f, x ∈ vals n f g := fun x hx => by simp [vals, hx]
  have mg : ∀ x ∈ g, x ∈ vals n f g := fun x hx => by simp [vals, hx]
  have hm : Monotone' c := hc.mono
  refine ⟨validStair_map hc hf, validStair_map hc hg, comparable_map hc mf mg, commonStep_map hc h0 hn mf mg, ?_⟩
  rw [pmin_map hm, pmax_map hm]
  unfold Typed.w
  rw [feats_map hc h0 hn (mem_pmin mf mg), feats_map hc h0 hn (mem_pmax mf mg), feats_map hc h0 hn mf,
    feats_map hc h0 hn mg]

/-! ## Expansion and compression -/

theorem vals_le {m n : Nat} {f g : List Nat} (hf : validStair m n f) (hg : validStair m n g) :
    ∀ x ∈ vals n f g, x ≤ n + 1 := by
  intro x hx
  simp only [vals, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx
  · omega
  · omega
  · exact hf.2.1 x hx
  · exact hg.2.1 x hx

/-- Enlarge the top gap by `D`. -/
def expand (n D : Nat) (x : Nat) : Nat := if x ≤ n then x else x + D

theorem faithful_expand {M m n D : Nat} {f g : List Nat} (hf : validStair m n f) (hg : validStair m n g)
    (hD : D % M = 0) : Faithful M n (n + D) (expand n D) (vals n f g) := by
  have hle := vals_le hf hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; unfold expand; split <;> split <;> omega
  · unfold expand; simp
  · unfold expand; rw [ite_eq_right (by omega)]; omega
  · intro x hx y hy h
    have := hle x hx
    have := hle y hy
    unfold expand; split <;> split <;> omega
  · intro x _
    unfold expand
    split
    · rfl
    · rw [Nat.add_mod, hD, Nat.add_zero, Nat.mod_mod]

/-- Remove the values `v, …, v+M-1`. -/
def shrink (v M : Nat) (x : Nat) : Nat := if x < v then x else max v (x - M)

theorem faithful_shrink {M n v : Nat} {f g : List Nat} (hv : 1 ≤ v) (hvM : v + M ≤ n + 1)
    (hfree : ∀ x ∈ vals n f g, x < v ∨ v + M ≤ x) : Faithful M n (n - M) (shrink v M) (vals n f g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; unfold shrink; split <;> split <;> omega
  · unfold shrink; rw [ite_eq_left (by omega)]
  · unfold shrink; rw [ite_eq_right (by omega)]; omega
  · intro x hx y hy h
    have := hfree x hx
    have := hfree y hy
    unfold shrink; split <;> split <;> omega
  · intro x hx
    have := hfree x hx
    unfold shrink
    split
    · rfl
    · rw [Nat.max_eq_right (by omega)]
      have e : x = (x - M) + M := by omega
      conv => rhs; rw [e]
      rw [Nat.add_mod_right]

/-- Pigeonhole: a list shorter than `J` misses some number below `J`. -/
theorem exists_not_mem : ∀ (J : Nat) (L : List Nat), L.length < J → ∃ j, j < J ∧ j ∉ L := by
  intro J
  induction J with
  | zero => intro L h; omega
  | succ J ih =>
    intro L h
    by_cases hJ : J ∈ L
    · have hpos := List.length_pos_of_mem hJ
      obtain ⟨j, hj, hjL⟩ := ih (L.erase J) (by rw [List.length_erase_of_mem hJ]; omega)
      refine ⟨j, by omega, fun hm => hjL ?_⟩
      exact (List.mem_erase_of_ne (by omega)).mpr hm
    · exact ⟨J, by omega, hJ⟩

/-- For `n ≥ M(2m+3)` some `M` consecutive values in `[1, n]` are not used by the pair. -/
theorem exists_free_block {M m n : Nat} {f g : List Nat} (hf : validStair m n f)
    (hg : validStair m n g) (hn : M * (2 * m + 3) ≤ n) :
    ∃ v, 1 ≤ v ∧ v + M ≤ n + 1 ∧ ∀ x ∈ vals n f g, x < v ∨ v + M ≤ x := by
  have hlen : ((f ++ g).map (fun x => (x - 1) / M)).length < 2 * m + 3 := by
    rw [List.length_map, List.length_append, hf.1, hg.1]; omega
  obtain ⟨j, hj, hjL⟩ := exists_not_mem _ _ hlen
  have hjM : (j + 1) * M ≤ (2 * m + 3) * M := Nat.mul_le_mul_right M (by omega)
  have hcomm : (2 * m + 3) * M = M * (2 * m + 3) := Nat.mul_comm _ _
  refine ⟨1 + j * M, by omega, by rw [Nat.add_mul] at hjM; omega, ?_⟩
  intro x hx
  have hle := vals_le hf hg x hx
  simp only [vals, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx
  · left; omega
  · right; rw [Nat.add_mul] at hjM; omega
  all_goals
    apply Classical.byContradiction
    intro hc
    apply hjL
    refine List.mem_map.mpr ⟨x, by simp [hx], ?_⟩
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul]; omega

/-! ## One check covers all sizes -/

/-- Lemma 3.6 (i), plain: a check at `N0 = M(2m+3) - 1` covers every `n ≡ N0 (mod M)`. -/
theorem condPlain_all (T : Typed) (m N0 : Nat) (hM : 1 ≤ T.M) (hN0 : N0 + 1 = T.M * (2 * m + 3))
    (hbase : CondPlain m N0 T.den (T.w N0)) : ∀ n, n % T.M = N0 % T.M → CondPlain m n T.den (T.w n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hres f g hf hg hcmp
    by_cases hn : n ≤ N0
    · have hD : (N0 - n) % T.M = 0 := by
        have := Nat.sub_mod_eq_zero_of_mod_eq hres.symm
        exact this
      have hc := faithful_expand hf hg hD (M := T.M)
      have e : n + (N0 - n) = N0 := by omega
      rw [e] at hc
      obtain ⟨hf', hg', hcmp', -, hw⟩ := transfer T hc hf hg
      rw [← hw]
      exact hbase _ _ hf' hg' (by rw [hcmp', hcmp])
    · obtain ⟨v, hv1, hvM, hfree⟩ := exists_free_block (M := T.M) hf hg (by omega)
      have hc := faithful_shrink hv1 hvM hfree (M := T.M)
      obtain ⟨hf', hg', hcmp', -, hw⟩ := transfer T hc hf hg
      have hres' : (n - T.M) % T.M = N0 % T.M := by
        rw [← hres]
        have e : n = (n - T.M) + T.M := by omega
        conv => rhs; rw [e]
        rw [Nat.add_mod_right]
      rw [← hw]
      exact ih (n - T.M) (by omega) hres' _ _ hf' hg' (by rw [hcmp', hcmp])

/-- Lemma 3.6 (i), disjoint version. -/
theorem condDisjoint_all (T : Typed) (m N0 : Nat) (hM : 1 ≤ T.M) (hN0 : N0 + 1 = T.M * (2 * m + 3))
    (hbase : CondDisjoint m N0 T.den (T.w N0)) : ∀ n, n % T.M = N0 % T.M → CondDisjoint m n T.den (T.w n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hres f g hf hg hcmp hcs
    by_cases hn : n ≤ N0
    · have hD : (N0 - n) % T.M = 0 := Nat.sub_mod_eq_zero_of_mod_eq hres.symm
      have hc := faithful_expand hf hg hD (M := T.M)
      have e : n + (N0 - n) = N0 := by omega
      rw [e] at hc
      obtain ⟨hf', hg', hcmp', hcs', hw⟩ := transfer T hc hf hg
      rw [← hw]
      exact hbase _ _ hf' hg' (by rw [hcmp', hcmp]) (by rw [hcs', hcs])
    · obtain ⟨v, hv1, hvM, hfree⟩ := exists_free_block (M := T.M) hf hg (by omega)
      have hc := faithful_shrink hv1 hvM hfree (M := T.M)
      obtain ⟨hf', hg', hcmp', hcs', hw⟩ := transfer T hc hf hg
      have hres' : (n - T.M) % T.M = N0 % T.M := by
        rw [← hres]
        have e : n = (n - T.M) + T.M := by omega
        conv => rhs; rw [e]
        rw [Nat.add_mod_right]
      rw [← hw]
      exact ih (n - T.M) (by omega) hres' _ _ hf' hg' (by rw [hcmp', hcmp]) (by rw [hcs', hcs])

end LTP.Closed
