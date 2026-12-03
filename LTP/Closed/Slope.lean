module

public import LTP.Closed.Phi

@[expose] public section

/-!
# Theorem 7.3 (Iwata's coefficient): `M(m, n) ≥ c_m (n - m + 2) - m` for all `m ≥ 1` and all `n`

The potential is `W(a(t))`, where `a(t)` is the activity vector of the staircase `t` and
`W(a) = (W(a') + W(a''))/2 + [a ≠ 0]/2` on the two halves `a'`, `a''` of `a` (`W(x) = x` for one entry). It is used
here scaled by `2^(dep l)` (`V`), which makes it integer-valued. The defect of a pair splits along the shared middle
row into the defects of the two halves (`dV_split`), and a table of 22 keys with values `0` and `1` that is closed
under gluing (`closure_ok`) bounds the defect of every pair by induction on `m` (`main`).
-/

namespace LTP.Closed.Slope

/-- The depth of the halving recursion on vectors of length `l`. -/
def dep : Nat → Nat
  | 0 => 0
  | 1 => 0
  | l + 2 => dep ((l + 3) / 2) + 1
decreasing_by omega

theorem dep_mono : ∀ b a, a ≤ b → dep a ≤ dep b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hab
    match a, b with
    | 0, _ => simp [dep]
    | 1, _ => simp [dep]
    | a + 2, 0 => omega
    | a + 2, 1 => omega
    | a + 2, b + 2 =>
      simp only [dep]
      have := ih ((b + 3) / 2) (by omega) ((a + 3) / 2) (by omega)
      omega

/-- The activity vector: entry `k` is `1` if kind `k` is active (`t_k > t_{k+1}`). -/
def act : List Nat → List Nat
  | x :: y :: t => (if y < x then 1 else 0) :: act (y :: t)
  | _ => []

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

/-! ## Activity vectors of split staircases -/

theorem length_act : ∀ t : List Nat, (act t).length = t.length - 1
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by simp only [act, List.length_cons, length_act (y :: t)]; omega

theorem act_split : ∀ (h : Nat) (t : List Nat), h + 1 ≤ t.length →
    act (t.take (h + 1)) ++ act (t.drop h) = act t
  | 0, [], hl => by simp at hl
  | 0, x :: t, _ => by simp [act]
  | h + 1, [], hl => by simp at hl
  | h + 1, [_], hl => by simp at hl
  | h + 1, x :: y :: t, hl => by
    simp only [List.take_succ_cons, List.drop_succ_cons]
    have ih := act_split h (y :: t) (by simp at hl ⊢; omega)
    rw [show List.take (h + 1) (y :: t) = y :: List.take h t from rfl] at ih
    simp only [act, List.cons_append]
    rw [ih]

theorem e_append (a b : List Nat) : e (a ++ b) = max (e a) (e b) := by
  unfold e
  rw [List.all_append]
  cases a.all (· == 0) <;> cases b.all (· == 0) <;> rfl

theorem e_le_one (a : List Nat) : e a ≤ 1 := by unfold e; split <;> omega

/-! ## Keys and the table -/

/-- The order relation of two values: `0` for `<`, `1` for `=`, `2` for `>`. -/
def sg (x y : Nat) : Nat := if x < y then 0 else if x = y then 1 else 2

/-- The key of a pair: nonempty activity of `f`, `g`, `pmin f g`, `pmax f g`, and the order relation of `f` and `g`
in the first and in the last row. -/
def key (f g : List Nat) : List Nat :=
  [e (act f), e (act g), e (act (pmin f g)), e (act (pmax f g)), sg f[0]! g[0]!,
    sg f[f.length - 1]! g[g.length - 1]!]

/-- The limit table of `ltp_merge_induct2.py 6` (22 keys, values `0` and `1`). -/
def K : List (List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0], 0), ([0, 0, 0, 0, 1, 1], 0), ([0, 0, 0, 0, 2, 2], 0), ([0, 1, 0, 1, 0, 0], 0),
   ([0, 1, 0, 1, 0, 1], 0), ([0, 1, 1, 0, 1, 2], 0), ([0, 1, 1, 0, 2, 2], 0), ([0, 1, 1, 1, 0, 2], 1),
   ([1, 0, 0, 1, 2, 1], 0), ([1, 0, 0, 1, 2, 2], 0), ([1, 0, 1, 0, 0, 0], 0), ([1, 0, 1, 0, 1, 0], 0),
   ([1, 0, 1, 1, 2, 0], 1), ([1, 1, 1, 1, 0, 0], 1), ([1, 1, 1, 1, 0, 1], 1), ([1, 1, 1, 1, 0, 2], 1),
   ([1, 1, 1, 1, 1, 0], 1), ([1, 1, 1, 1, 1, 1], 1), ([1, 1, 1, 1, 1, 2], 1), ([1, 1, 1, 1, 2, 0], 1),
   ([1, 1, 1, 1, 2, 1], 1), ([1, 1, 1, 1, 2, 2], 1)]

def inK (k : List Nat) : Bool := (K.lookup k).isSome
def B (k : List Nat) : Nat := (K.lookup k).getD 1

theorem mem_of_lookup {k : List Nat} {b : Nat} (h : K.lookup k = some b) : (k, b) ∈ K := by
  obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp h
  rw [hl]
  simp

def glue (k₁ k₂ : List Nat) : List Nat :=
  [max k₁[0]! k₂[0]!, max k₁[1]! k₂[1]!, max k₁[2]! k₂[2]!, max k₁[3]! k₂[3]!, k₁[4]!, k₂[5]!]

def Eof (k : List Nat) : Int := (k[2]! : Int) + k[3]! - k[0]! - k[1]!

/-- Closure under gluing: two keys of the table that agree on the shared row glue to a key of the table, and
`B₁ + B₂ + E ≤ 2 B` for the glued key. -/
def closureOK : Bool :=
  K.all (fun p₁ => K.all (fun p₂ => !(p₁.1[5]! == p₂.1[4]!) ||
    (inK (glue p₁.1 p₂.1) && decide ((p₁.2 : Int) + p₂.2 + Eof (glue p₁.1 p₂.1) ≤ 2 * (B (glue p₁.1 p₂.1) : Int)))))

theorem closure_ok : closureOK = true := by decide

theorem B_le_one {k : List Nat} (hk : inK k = true) : B k ≤ 1 := by
  unfold inK at hk
  unfold B
  have hall : ∀ p ∈ K, p.2 ≤ 1 := by decide
  cases h : K.lookup k with
  | none => rw [h] at hk; simp at hk
  | some v =>
    simp only [Option.getD_some]
    have := mem_of_lookup h
    exact hall (k, v) this

/-! ## The defect splits along the middle row -/

/-- The defect of a pair for the scaled potential. -/
def dV (f g : List Nat) : Int := V (act (pmin f g)) + V (act (pmax f g)) - V (act f) - V (act g)

theorem V_split (a : List Nat) (h2 : 2 ≤ a.length) :
    V a = V (a.take ((a.length + 1) / 2)) +
      2 ^ (dep a.length - 1 - dep (a.length - (a.length + 1) / 2)) * V (a.drop ((a.length + 1) / 2)) +
      2 ^ (dep a.length - 1) * (e a : Int) := by
  rw [V, dite_eq_right (by omega)]

theorem act_take {m h : Nat} {t : List Nat} (hl : t.length = m + 1) (hh : h + 1 ≤ m + 1) :
    (act t).take h = act (t.take (h + 1)) := by
  rw [← act_split h t (by omega)]
  exact List.take_left' (by rw [length_act, List.length_take]; omega)

theorem act_drop {m h : Nat} {t : List Nat} (hl : t.length = m + 1) (hh : h + 1 ≤ m + 1) :
    (act t).drop h = act (t.drop h) := by
  rw [← act_split h t (by omega)]
  exact List.drop_left' (by rw [length_act, List.length_take]; omega)

theorem pmin_take (k : Nat) (f g : List Nat) : pmin (f.take k) (g.take k) = (pmin f g).take k := by
  unfold pmin; rw [List.take_zipWith]
theorem pmax_take (k : Nat) (f g : List Nat) : pmax (f.take k) (g.take k) = (pmax f g).take k := by
  unfold pmax; rw [List.take_zipWith]
theorem pmin_drop (k : Nat) (f g : List Nat) : pmin (f.drop k) (g.drop k) = (pmin f g).drop k := by
  unfold pmin; rw [List.drop_zipWith]
theorem pmax_drop (k : Nat) (f g : List Nat) : pmax (f.drop k) (g.drop k) = (pmax f g).drop k := by
  unfold pmax; rw [List.drop_zipWith]

theorem length_pmin {f g : List Nat} (h : f.length = g.length) : (pmin f g).length = f.length := by
  unfold pmin; rw [List.length_zipWith, h, Nat.min_self]
theorem length_pmax {f g : List Nat} (h : f.length = g.length) : (pmax f g).length = f.length := by
  unfold pmax; rw [List.length_zipWith, h, Nat.min_self]

/-- `V` of the activity of a staircase of `m+1 ≥ 3` rows, through the two halves of the staircase. -/
theorem V_act_split {m : Nat} (hm : 2 ≤ m) {t : List Nat} (hl : t.length = m + 1) :
    V (act t) = V (act (t.take ((m + 1) / 2 + 1))) +
      2 ^ (dep m - 1 - dep (m - (m + 1) / 2)) * V (act (t.drop ((m + 1) / 2))) + 2 ^ (dep m - 1) * (e (act t) : Int) := by
  have hla : (act t).length = m := by rw [length_act, hl]; omega
  rw [V_split (act t) (by omega), hla, act_take hl (by omega), act_drop hl (by omega)]

theorem dV_split {m : Nat} (hm : 2 ≤ m) {f g : List Nat} (hf : f.length = m + 1) (hg : g.length = m + 1) :
    dV f g = dV (f.take ((m + 1) / 2 + 1)) (g.take ((m + 1) / 2 + 1)) +
      2 ^ (dep m - 1 - dep (m - (m + 1) / 2)) * dV (f.drop ((m + 1) / 2)) (g.drop ((m + 1) / 2)) +
      2 ^ (dep m - 1) * ((e (act (pmin f g)) : Int) + e (act (pmax f g)) - e (act f) - e (act g)) := by
  have hmin : (pmin f g).length = m + 1 := by rw [length_pmin (by rw [hf, hg]), hf]
  have hmax : (pmax f g).length = m + 1 := by rw [length_pmax (by rw [hf, hg]), hf]
  unfold dV
  rw [V_act_split hm hmin, V_act_split hm hmax, V_act_split hm hf, V_act_split hm hg,
    ← pmin_take, ← pmax_take, ← pmin_drop, ← pmax_drop]
  generalize (2 : Int) ^ (dep m - 1 - dep (m - (m + 1) / 2)) = P
  generalize (2 : Int) ^ (dep m - 1) = Q
  rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add]
  omega

theorem dep_succ {m : Nat} (hm : 2 ≤ m) : dep m = dep ((m + 1) / 2) + 1 := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  simp only [dep]

/-! ## The induction on the number of kinds -/

/-- Nonincreasing. -/
def Desc (t : List Nat) : Prop := ∀ i, i + 1 < t.length → t[i+1]! ≤ t[i]!

theorem Desc.take {t : List Nat} (h : Desc t) (k : Nat) : Desc (t.take k) := by
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_take,
    ite_eq_left (by omega), ite_eq_left (by omega), ← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]
  exact h i (by omega)

theorem Desc.drop {t : List Nat} (h : Desc t) (k : Nat) : Desc (t.drop k) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
    ← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD, show k + (i + 1) = (k + i) + 1 by omega]
  exact h (k + i) (by omega)

theorem getElem!_take' {t : List Nat} {k i : Nat} (hi : i < k) : (t.take k)[i]! = t[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi, ← List.getElem!_eq_getElem?_getD]

theorem getElem!_drop' (t : List Nat) (k i : Nat) : (t.drop k)[i]! = t[k + i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]

theorem e_act_split {m h : Nat} {t : List Nat} (hl : t.length = m + 1) (hh : h + 1 ≤ m + 1) :
    e (act t) = max (e (act (t.take (h + 1)))) (e (act (t.drop h))) := by
  rw [← e_append, act_split h t (by omega)]

theorem key_split {m : Nat} (hm : 2 ≤ m) {f g : List Nat} (hf : f.length = m + 1) (hg : g.length = m + 1) :
    key f g = glue (key (f.take ((m + 1) / 2 + 1)) (g.take ((m + 1) / 2 + 1)))
      (key (f.drop ((m + 1) / 2)) (g.drop ((m + 1) / 2))) := by
  have hmin : (pmin f g).length = m + 1 := by rw [length_pmin (by rw [hf, hg]), hf]
  have hmax : (pmax f g).length = m + 1 := by rw [length_pmax (by rw [hf, hg]), hf]
  unfold key glue
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.length_drop, hf, hg]
  have hh : (m + 1) / 2 + 1 ≤ m + 1 := by omega
  rw [pmin_take, pmax_take, pmin_drop, pmax_drop,
    ← e_act_split (h := (m + 1) / 2) hf hh, ← e_act_split (h := (m + 1) / 2) hg hh,
    ← e_act_split (h := (m + 1) / 2) hmin hh, ← e_act_split (h := (m + 1) / 2) hmax hh,
    getElem!_take' (by omega), getElem!_take' (by omega), getElem!_drop',
    getElem!_drop', show (m + 1) / 2 + (m + 1 - (m + 1) / 2 - 1) = m + 1 - 1 by omega]

theorem key_glue {m : Nat} (hm : 2 ≤ m) {f g : List Nat} (hf : f.length = m + 1) (hg : g.length = m + 1) :
    (key (f.take ((m + 1) / 2 + 1)) (g.take ((m + 1) / 2 + 1)))[5]! =
      (key (f.drop ((m + 1) / 2)) (g.drop ((m + 1) / 2)))[4]! := by
  unfold key
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.length_take, hf, hg]
  rw [show min ((m + 1) / 2 + 1) (m + 1) - 1 = (m + 1) / 2 by omega, getElem!_take' (by omega),
    getElem!_take' (by omega), getElem!_drop', getElem!_drop']
  rfl

theorem two_of_length {t : List Nat} (h : t.length = 1 + 1) : ∃ a b, t = [a, b] := by
  match t, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem V_single (b : Nat) : V [b] = b := by
  rw [V, dite_eq_left (by simp)]
  simp

/-- The case of one kind: finitely many order patterns of four values. -/
theorem base1 (f0 f1 g0 g1 : Nat) (hf : f1 ≤ f0) (hg : g1 ≤ g0) :
    inK (key [f0, f1] [g0, g1]) = true ∧ dV [f0, f1] [g0, g1] ≤ 2 ^ dep 1 * (B (key [f0, f1] [g0, g1]) : Int) := by
  simp only [dV, key, act, pmin, pmax, List.zipWith_cons_cons, List.zipWith_nil_left, V_single, e, sg, dep,
    List.length_cons, List.length_nil, List.getElem!_cons_zero, List.getElem!_cons_succ, List.all_cons, List.all_nil]
  rcases Nat.lt_trichotomy f0 g0 with h1 | h1 | h1 <;>
  rcases Nat.lt_trichotomy f1 g1 with h2 | h2 | h2 <;>
  rcases Nat.lt_or_ge f1 g0 with h3 | h3 <;>
  rcases Nat.lt_or_ge g1 f0 with h4 | h4 <;>
  rcases Nat.lt_or_ge f1 f0 with h5 | h5 <;>
  rcases Nat.lt_or_ge g1 g0 with h6 | h6 <;>
  simp (disch := omega) only [Nat.min_def, Nat.max_def, ite_eq_left, ite_eq_right] <;> decide

/-- The induction on the number of kinds: every pair of nonincreasing lists of `m+1 ≥ 2` values has a key in the
table and a defect at most `2^(dep m)` times the table value. -/
theorem main : ∀ m, 1 ≤ m → ∀ f g : List Nat, f.length = m + 1 → g.length = m + 1 → Desc f → Desc g →
    inK (key f g) = true ∧ dV f g ≤ 2 ^ dep m * (B (key f g) : Int) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm f g hf hg hdf hdg
    by_cases h1 : m = 1
    · subst h1
      obtain ⟨f0, f1, rfl⟩ := two_of_length hf
      obtain ⟨g0, g1, rfl⟩ := two_of_length hg
      have a := hdf 0 (by simp)
      have b := hdg 0 (by simp)
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at a b
      exact base1 f0 f1 g0 g1 a b
    · have hm2 : 2 ≤ m := by omega
      have hh1 : 1 ≤ (m + 1) / 2 := by omega
      have hh2 : (m + 1) / 2 < m := by omega
      obtain ⟨hk1, hd1⟩ := ih ((m + 1) / 2) hh2 hh1 (f.take ((m + 1) / 2 + 1)) (g.take ((m + 1) / 2 + 1))
        (by rw [List.length_take, hf]; omega) (by rw [List.length_take, hg]; omega) (hdf.take _) (hdg.take _)
      obtain ⟨hk2, hd2⟩ := ih (m - (m + 1) / 2) (by omega) (by omega) (f.drop ((m + 1) / 2)) (g.drop ((m + 1) / 2))
        (by rw [List.length_drop, hf]; omega) (by rw [List.length_drop, hg]; omega) (hdf.drop _) (hdg.drop _)
      generalize hk₁ : key (f.take ((m + 1) / 2 + 1)) (g.take ((m + 1) / 2 + 1)) = k₁ at hk1 hd1
      generalize hk₂ : key (f.drop ((m + 1) / 2)) (g.drop ((m + 1) / 2)) = k₂ at hk2 hd2
      have hglue : k₁[5]! = k₂[4]! := by rw [← hk₁, ← hk₂]; exact key_glue hm2 hf hg
      have hkey : key f g = glue k₁ k₂ := by rw [key_split hm2 hf hg, hk₁, hk₂]
      -- the closure check for k₁, k₂
      unfold inK at hk1 hk2
      obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp hk1
      obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp hk2
      have hB1 : B k₁ = b₁ := by unfold B; rw [hb₁]; rfl
      have hB2 : B k₂ = b₂ := by unfold B; rw [hb₂]; rfl
      have hcl := List.all_eq_true.mp (List.all_eq_true.mp closure_ok (k₁, b₁) (mem_of_lookup hb₁))
        (k₂, b₂) (mem_of_lookup hb₂)
      simp only [hglue, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hcl
      obtain ⟨hin, hineq⟩ := hcl
      refine ⟨by rw [hkey]; exact hin, ?_⟩
      rw [dV_split hm2 hf hg, hkey]
      rw [hB1] at hd1
      rw [hB2] at hd2
      -- powers of two
      have hdep : dep m = dep ((m + 1) / 2) + 1 := dep_succ hm2
      have hmono : dep (m - (m + 1) / 2) ≤ dep ((m + 1) / 2) := dep_mono _ _ (by omega)
      have hQ : dep m - 1 = dep ((m + 1) / 2) := by omega
      have hP : (2 : Int) ^ (dep m - 1 - dep (m - (m + 1) / 2)) * 2 ^ dep (m - (m + 1) / 2) = 2 ^ dep ((m + 1) / 2) := by
        rw [← Int.pow_add, hQ, Nat.sub_add_cancel hmono]
      have hE : (e (act (pmin f g)) : Int) + e (act (pmax f g)) - e (act f) - e (act g) = Eof (glue k₁ k₂) := by
        rw [← hkey]; unfold Eof key; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [hE]
      generalize (2 : Int) ^ (dep m - 1 - dep (m - (m + 1) / 2)) = P at hP ⊢
      rw [hQ]
      have hPnn : 0 ≤ P := by
        apply Classical.byContradiction; intro hn
        have : P * 2 ^ dep (m - (m + 1) / 2) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (Int.pow_pos (by decide))
        have : (0 : Int) < 2 ^ dep ((m + 1) / 2) := Int.pow_pos (by decide)
        omega
      have h2 : P * dV (f.drop ((m + 1) / 2)) (g.drop ((m + 1) / 2)) ≤ 2 ^ dep ((m + 1) / 2) * (b₂ : Int) := by
        have := Int.mul_le_mul_of_nonneg_left hd2 hPnn
        rw [← Int.mul_assoc, hP] at this
        exact this
      have h3 : (2 : Int) ^ dep ((m + 1) / 2) * ((b₁ : Int) + b₂ + Eof (glue k₁ k₂)) ≤
          2 ^ dep ((m + 1) / 2) * (2 * (B (glue k₁ k₂) : Int)) :=
        Int.mul_le_mul_of_nonneg_left hineq (Int.le_of_lt (Int.pow_pos (by decide)))
      rw [hdep, Int.pow_succ]
      rw [Int.mul_add, Int.mul_add] at h3
      have e4 : (2 : Int) ^ dep ((m + 1) / 2) * (2 * (B (glue k₁ k₂) : Int)) =
          2 ^ dep ((m + 1) / 2) * 2 * (B (glue k₁ k₂) : Int) := by rw [Int.mul_assoc]
      rw [e4] at h3
      omega

/-! ## The potential, its constraints and `Phi` -/

/-- The potential of Theorem 7.3, times `2^(dep m)`. -/
def w (t : List Nat) : Int := V (act t)

theorem pow2_pos (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem cond (m n : Nat) (hm : 1 ≤ m) : CondPlain m n (2 ^ dep m) w := by
  intro f g hf hg _
  obtain ⟨hk, hd⟩ := main m hm f g hf.1 hg.1 hf.2.2 hg.2.2
  have hB : (B (key f g) : Int) ≤ 1 := by have := B_le_one hk; omega
  have := Int.mul_le_mul_of_nonneg_left hB (Int.le_of_lt (pow2_pos (dep m)))
  rw [Int.mul_one] at this
  unfold dV at hd
  unfold w
  omega

theorem sum_take_drop (a : List Nat) (k : Nat) : (a.take k).sum + (a.drop k).sum = a.sum := by
  rw [← List.sum_append_nat, List.take_append_drop]

theorem V_nonneg : ∀ L (a : List Nat), a.length = L → 0 ≤ V a := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro a hl
    by_cases h : L ≤ 1
    · rw [V, dite_eq_left (by omega)]; omega
    · rw [V_split a (by omega)]
      have h1 := ih _ (by rw [List.length_take]; omega) (a.take ((a.length + 1) / 2)) rfl
      have h2 := ih _ (by rw [List.length_drop]; omega) (a.drop ((a.length + 1) / 2)) rfl
      have p1 := Int.mul_nonneg (Int.le_of_lt (pow2_pos (dep a.length - 1 - dep (a.length - (a.length + 1) / 2)))) h2
      have p2 := Int.mul_nonneg (Int.le_of_lt (pow2_pos (dep a.length - 1))) (Int.natCast_nonneg (e a))
      omega

theorem all_zero_of_sum {a : List Nat} (h : a.sum = 0) : ∀ x ∈ a, x = 0 :=
  List.sum_eq_zero_iff_forall_eq_nat.mp h

theorem e_of_sum_zero {a : List Nat} (h : a.sum = 0) : e a = 0 := by
  unfold e
  rw [ite_eq_left]
  exact List.all_eq_true.mpr (fun x hx => by rw [all_zero_of_sum h x hx]; rfl)

theorem e_of_sum_pos {a : List Nat} (h : 0 < a.sum) : e a = 1 := by
  unfold e
  rw [ite_eq_right]
  intro hall
  have h0 : ∀ x ∈ a, x = 0 := fun x hx => by have := List.all_eq_true.mp hall x hx; simpa using this
  have := List.sum_eq_zero_iff_forall_eq_nat.mpr h0
  omega

theorem V_sum_zero : ∀ L (a : List Nat), a.length = L → a.sum = 0 → V a = 0 := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro a hl hs
    by_cases h : L ≤ 1
    · rw [V, dite_eq_left (by omega), hs]; rfl
    · have ht := sum_take_drop a ((a.length + 1) / 2)
      rw [V_split a (by omega), ih _ (by rw [List.length_take]; omega) _ rfl (by omega),
        ih _ (by rw [List.length_drop]; omega) _ rfl (by omega), e_of_sum_zero hs]
      simp

theorem V_one : ∀ L (a : List Nat), a.length = L → a.sum = 1 → V a = 2 ^ dep L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro a hl hs
    by_cases h : L ≤ 1
    · rw [V, dite_eq_left (by omega), hs]
      have : L = 1 := by
        rcases (by omega : L = 0 ∨ L = 1) with h0 | h0
        · rw [h0, List.length_eq_zero_iff] at hl; rw [hl] at hs; simp at hs
        · exact h0
      rw [this]; simp [dep]
    · have ht := sum_take_drop a ((a.length + 1) / 2)
      have hdep : dep L = dep ((L + 1) / 2) + 1 := dep_succ (by omega)
      have hmono : dep (L - (L + 1) / 2) ≤ dep ((L + 1) / 2) := dep_mono _ _ (by omega)
      rw [V_split a (by omega), e_of_sum_pos (by omega), hl]
      rw [hl] at ht
      rcases (by omega : (a.take ((L + 1) / 2)).sum = 1 ∧ (a.drop ((L + 1) / 2)).sum = 0 ∨
          (a.take ((L + 1) / 2)).sum = 0 ∧ (a.drop ((L + 1) / 2)).sum = 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ih ((L + 1) / 2) (by omega) (a.take ((L + 1) / 2)) (by rw [List.length_take, hl]; omega) h1,
          V_sum_zero _ (a.drop ((L + 1) / 2)) rfl h2, hdep,
          show dep ((L + 1) / 2) + 1 - 1 = dep ((L + 1) / 2) by omega, Int.pow_succ]
        omega
      · rw [V_sum_zero _ (a.take ((L + 1) / 2)) rfl h1,
          ih (L - (L + 1) / 2) (by omega) (a.drop ((L + 1) / 2)) (by rw [List.length_drop, hl]) h2, hdep,
          show dep ((L + 1) / 2) + 1 - 1 = dep ((L + 1) / 2) by omega, ← Int.pow_add,
          Nat.sub_add_cancel hmono, Int.pow_succ]
        omega

/-- The weight of the all-active vector of length `m`, times `2^(dep m)`; `c_m = C m / 2^(dep m)`. -/
def C (m : Nat) : Int := V (List.replicate m 1)

theorem act_eq : ∀ t : List Nat, act t = (List.range (t.length - 1)).map (fun k => if t[k+1]! < t[k]! then 1 else 0)
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
    rw [act, act_eq (y :: r)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Function.comp_def, Nat.succ_eq_add_one]

theorem getElem!_map_range (L k : Nat) (F : Nat → Nat) (hk : k < L) : ((List.range L).map F)[k]! = F k := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem act_Ost (m n x : Nat) (h1 : m ≤ x) (h2 : x ≤ n + 1) : act (Ost m n x) = List.replicate m 1 := by
  rw [act_eq]
  unfold Ost
  rw [List.length_map, List.length_range, Nat.add_sub_cancel]
  apply List.eq_replicate_iff.mpr
  refine ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  have hk' := List.mem_range.mp hk
  rw [getElem!_map_range _ _ _ (by omega), getElem!_map_range _ _ _ (by omega), ite_eq_left]
  omega

theorem getElem!_replicate' {n i v : Nat} (h : i < n) : (List.replicate n v)[i]! = v := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left h, Option.getD_some]

theorem act_Bst (m v : Nat) : act (Bst m v) = List.replicate m 0 := by
  rw [act_eq]
  unfold Bst
  rw [List.length_replicate, Nat.add_sub_cancel]
  apply List.eq_replicate_iff.mpr
  refine ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  have hk' := List.mem_range.mp hk
  rw [getElem!_replicate' (by omega), getElem!_replicate' (by omega), ite_eq_right (Nat.lt_irrefl v)]

theorem sum_indicator : ∀ (L j : Nat), j < L → ((List.range L).map (fun k => if k = j then 1 else 0)).sum = 1
  | 0, _, h => absurd h (by omega)
  | L + 1, j, h => by
    rw [List.range_succ, List.map_append, List.sum_append_nat]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hj : j = L
    · subst hj
      have : ((List.range j).map (fun k => if k = j then 1 else 0)).sum = 0 := by
        apply List.sum_eq_zero_iff_forall_eq_nat.mpr
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        rw [ite_eq_right (by have := List.mem_range.mp hk; omega)]
      rw [this, ite_eq_left rfl]
      omega
    · rw [sum_indicator L j (by omega), ite_eq_right (fun e => hj e.symm)]
      omega

theorem act_Ast_sum (m n c : Nat) (hc : c < m) : (act (Ast m n c)).sum = 1 ∧ (act (Ast m n c)).length = m := by
  rw [act_eq]
  unfold Ast
  rw [List.length_map, List.length_range, Nat.add_sub_cancel]
  refine ⟨?_, by rw [List.length_map, List.length_range]⟩
  refine Eq.trans ?_ (sum_indicator m (m - 1 - c) (by omega))
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [getElem!_map_range _ _ _ (by omega), getElem!_map_range _ _ _ (by omega)]
  by_cases hkc : k = m - 1 - c
  · rw [ite_eq_left hkc, ite_eq_left (by rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega)]
  · rw [ite_eq_right hkc, ite_eq_right]
    intro hlt
    by_cases h1 : m ≤ c + (k + 1)
    · rw [ite_eq_left h1] at hlt
      by_cases h2 : m ≤ c + k
      · rw [ite_eq_left h2] at hlt; omega
      · omega
    · rw [ite_eq_right h1] at hlt
      by_cases h2 : m ≤ c + k
      · omega
      · rw [ite_eq_right h2] at hlt; omega

theorem rsum_const (N : Nat) (c : Int) : rsum N (fun _ => c) = N * c := by
  induction N with
  | zero => simp [rsum]
  | succ N ih => rw [rsum_succ, ih, Int.natCast_add_one, Int.add_mul, Int.one_mul]

theorem rsum_nonneg' {N : Nat} {F : Nat → Int} (h : ∀ i, i < N → 0 ≤ F i) : 0 ≤ rsum N F := by
  induction N with
  | zero => simp [rsum]
  | succ N ih => rw [rsum_succ]; have := ih (fun i hi => h i (by omega)); have := h N (by omega); omega

theorem phi_lower (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n + 2) :
    C m * ((n : Int) + 2 - m) - m * 2 ^ dep m ≤ phi m n w := by
  rw [phi_eq]
  unfold PhiX
  have hB : rsum n (fun i => w (Bst m (i + 1))) = 0 := by
    rw [rsum_congr (G := fun _ => 0) (fun i _ => by
      unfold w; rw [act_Bst]; exact V_sum_zero _ _ rfl (by rw [List.sum_replicate_nat]; omega)), rsum_const]
    omega
  have hA : rsum m (fun c => w (Ast m n c)) = m * 2 ^ dep m := by
    rw [rsum_congr (G := fun _ => 2 ^ dep m) (fun c hc => by
      unfold w; obtain ⟨h1, h2⟩ := act_Ast_sum m n c hc; rw [V_one _ _ h2 h1]), rsum_const]
  have hO : C m * ((n : Int) + 2 - m) ≤ rsum (n + m) (fun i => w (Ost m n (i + 1))) := by
    have e1 : n + m = (m - 1) + ((n + 2 - m) + (m - 1)) := by omega
    rw [e1, rsum_add, rsum_add]
    have hmid : rsum (n + 2 - m) (fun j => w (Ost m n (m - 1 + j + 1))) = ((n + 2 - m : Nat) : Int) * C m := by
      rw [rsum_congr (G := fun _ => C m) (fun j hj => by
        unfold w C; rw [act_Ost m n _ (by omega) (by omega)]), rsum_const]
    have hl := rsum_nonneg' (N := m - 1) (F := fun i => w (Ost m n (i + 1))) (fun i _ => V_nonneg _ _ rfl)
    have hr := rsum_nonneg' (N := m - 1) (F := fun j => w (Ost m n (m - 1 + (n + 2 - m + j) + 1)))
      (fun i _ => V_nonneg _ _ rfl)
    have hcast : ((n + 2 - m : Nat) : Int) = (n : Int) + 2 - m := by omega
    rw [hcast, Int.mul_comm] at hmid
    simp only [Nat.add_assoc] at hmid hr ⊢
    omega
  omega

/-- Theorem 7.3 in integer form: `2^(dep m) |N| ≥ C_m (n + 2 - m) - m 2^(dep m)`. -/
theorem slope_lower_int (m n : Nat) (hm : 1 ≤ m) (N : Network (m + n)) (hN : Merges m n N) :
    C m * ((n : Int) + 2 - m) - m * 2 ^ dep m ≤ 2 ^ dep m * N.length := by
  have hb := lower_bound_plain m n (2 ^ dep m) w (cond m n hm) (Int.le_of_lt (pow2_pos _)) N hN
  by_cases hmn : m ≤ n + 2
  · exact Int.le_trans (phi_lower m n hm hmn) hb
  · have hC : 0 ≤ C m := V_nonneg _ _ rfl
    have h1 : C m * ((n : Int) + 2 - m) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hC (by omega)
    have h2 : (0 : Int) ≤ 2 ^ dep m * N.length := Int.mul_nonneg (Int.le_of_lt (pow2_pos _)) (Int.natCast_nonneg _)
    have h3 : (0 : Int) ≤ m * 2 ^ dep m := Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (pow2_pos _))
    omega

/-- Iwata's coefficient: `c m = C m / 2^(dep m)`. -/
def c (m : Nat) : Rat := (C m : Rat) / 2 ^ dep m

theorem rat_pow_add (q : Rat) (a b : Nat) : q ^ (a + b) = q ^ a * q ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem C_rec {m : Nat} (hm : 2 ≤ m) :
    C m = C ((m + 1) / 2) + 2 ^ (dep m - 1 - dep (m / 2)) * C (m / 2) + 2 ^ (dep m - 1) := by
  unfold C
  rw [V_split (List.replicate m 1) (by rw [List.length_replicate]; omega), List.length_replicate,
    List.take_replicate, List.drop_replicate, e_of_sum_pos (by rw [List.sum_replicate_nat]; omega),
    show min ((m + 1) / 2) m = (m + 1) / 2 by omega, show m - (m + 1) / 2 = m / 2 by omega]
  omega

/-- `c` satisfies the recursion of the paper: `c 1 = 1` and `c m = (c ⌈m/2⌉ + c ⌊m/2⌋)/2 + 1/2`. -/
theorem c_one : c 1 = 1 := by
  unfold c C
  rw [show List.replicate 1 1 = [1] from rfl, V_single]
  simp [dep]
  grind

theorem c_rec {m : Nat} (hm : 2 ≤ m) : c m = (c ((m + 1) / 2) + c (m / 2)) / 2 + 1 / 2 := by
  have hdep : dep m = dep ((m + 1) / 2) + 1 := dep_succ hm
  have hmono : dep (m / 2) ≤ dep ((m + 1) / 2) := dep_mono _ _ (by omega)
  have hk : dep m - 1 - dep (m / 2) + dep (m / 2) = dep ((m + 1) / 2) := by omega
  have hC : (C m : Rat) = C ((m + 1) / 2) + (2 : Rat) ^ (dep m - 1 - dep (m / 2)) * C (m / 2) +
      (2 : Rat) ^ (dep m - 1 - dep (m / 2)) * 2 ^ dep (m / 2) := by
    rw [C_rec hm, ← rat_pow_add, hk, show dep m - 1 = dep ((m + 1) / 2) by omega]
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
  have hT : (2 : Rat) ^ dep m = 2 * ((2 : Rat) ^ (dep m - 1 - dep (m / 2)) * 2 ^ dep (m / 2)) := by
    rw [← rat_pow_add, hk, hdep, Rat.pow_succ, Rat.mul_comm]
  have hZ : (2 : Rat) ^ dep ((m + 1) / 2) = (2 : Rat) ^ (dep m - 1 - dep (m / 2)) * 2 ^ dep (m / 2) := by
    rw [← rat_pow_add, hk]
  have hx : (2 : Rat) ^ (dep m - 1 - dep (m / 2)) ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have hy : (2 : Rat) ^ dep (m / 2) ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  unfold c
  rw [hC, hT, hZ]
  generalize (2 : Rat) ^ (dep m - 1 - dep (m / 2)) = x at hx ⊢
  generalize (2 : Rat) ^ dep (m / 2) = y at hy ⊢
  grind

/-- Theorem 7.3: `M(m, n) ≥ c_m (n - m + 2) - m` for every `m ≥ 1` and every `n`. -/
theorem slope_lower (m n : Nat) (hm : 1 ≤ m) :
    ∀ N : Network (m + n), Merges m n N → c m * ((n : Rat) + 2 - m) - m ≤ (N.length : Rat) := by
  intro N hN
  have h := slope_lower_int m n hm N hN
  have hq : (0 : Rat) < 2 ^ dep m := Rat.pow_pos (by decide)
  have hq0 : (2 : Rat) ^ dep m ≠ 0 := Rat.ne_of_gt hq
  have hcast : ((C m * ((n : Int) + 2 - m) - m * 2 ^ dep m : Int) : Rat) ≤ ((2 ^ dep m * N.length : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr h
  simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow, Rat.intCast_natCast,
    Rat.intCast_ofNat] at hcast
  apply Rat.le_of_mul_le_mul_left _ hq
  have e1 : ∀ X : Rat, (2 : Rat) ^ dep m * (c m * X - m) = (C m : Rat) * X - m * 2 ^ dep m := by
    intro X
    unfold c
    rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm (2 ^ dep m) ((C m : Rat) / 2 ^ dep m),
      Rat.div_mul_cancel hq0, Rat.mul_comm (2 ^ dep m) (m : Rat), ← Rat.sub_eq_add_neg]
  rw [e1]
  exact hcast

end LTP.Closed.Slope
