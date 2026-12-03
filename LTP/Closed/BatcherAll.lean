module

public import LTP.Batcher

@[expose] public section

/-!
# Batcher's odd-even merge merges for every `(m, n)`

`batcher m n` merges `m` and `n` inputs (`batcher_merges`) and has `batcherC (m + n) m n` comparators
(`batcher_length`), for all `m` and `n`. The proof follows the recursion of `oddEven fuel P m n` on a list `P` of
increasing positions. On a grid input along `P` (two sorted 0-1 chains), the recursive merge on the even-index entries
of both chains (`evenPos`) and the one on the odd-index entries (`oddPos`) leave each of these position lists sorted.
Which two values meet in the last layer of comparators `(P[2t+1], P[2t+2])` is then index arithmetic (`final_ok`,
by `omega`). The 0-1 principle of `ZeroOne.lean` (`merges_of_grid`) extends the result to all inputs.
-/

namespace LTP.Closed.Bat

open LTP

-- one thread: parallel elaboration of many theorems fails to create threads under ulimit -v
set_option Elab.async false

/-! ## Lists by index -/

theorem getD_alt : ∀ (l : List Nat) (k : Nat), (alt l).getD k 0 = l.getD (2 * k) 0
  | _ :: _ :: _, 0 => by simp [alt]
  | x :: y :: l, k + 1 => by
    rw [show alt (x :: y :: l) = x :: alt l from rfl, List.getD_cons_succ, getD_alt l k,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
  | [_], 0 => by simp [alt]
  | [x], k + 1 => by
    rw [show alt [x] = [x] from rfl, List.getD_cons_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      List.getD_cons_succ]
    rfl
  | [], _ => by simp [alt]

theorem length_alt : ∀ l : List Nat, (alt l).length = (l.length + 1) / 2
  | _ :: _ :: l => by simp only [alt, List.length_cons, length_alt l]; omega
  | [_] => by simp [alt]
  | [] => rfl

theorem getD_tail (l : List Nat) (k : Nat) : l.tail.getD k 0 = l.getD (k + 1) 0 := by
  cases l <;> simp

theorem getD_take (l : List Nat) (m k : Nat) : (l.take m).getD k 0 = if k < m then l.getD k 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getD_eq_getElem?_getD]
  split <;> simp

theorem getD_drop (l : List Nat) (m k : Nat) : (l.drop m).getD k 0 = l.getD (m + k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]

theorem getD_append (l₁ l₂ : List Nat) (k : Nat) :
    (l₁ ++ l₂).getD k 0 = if k < l₁.length then l₁.getD k 0 else l₂.getD (k - l₁.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega)]

theorem getD_range {N k : Nat} (h : k < N) : (List.range N).getD k 0 = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range h]
  rfl

/-! ## The positions of the two recursive merges -/

/-- The positions of the even-index entries of both chains, and of the odd-index entries. -/
def evenPos (P : List Nat) (m : Nat) : List Nat := alt (P.take m) ++ alt (P.drop m)
def oddPos (P : List Nat) (m : Nat) : List Nat := alt (P.take m).tail ++ alt (P.drop m).tail

/-- The index in `P` of entry `a` of `evenPos P m`, and of entry `b` of `oddPos P m`. -/
def eIdx (m a : Nat) : Nat := if a < (m + 1) / 2 then 2 * a else m + 2 * (a - (m + 1) / 2)
def oIdx (m b : Nat) : Nat := if b < m / 2 then 2 * b + 1 else m + 2 * (b - m / 2) + 1

theorem length_evenPos {P : List Nat} {m n : Nat} (h : P.length = m + n) :
    (evenPos P m).length = (m + 1) / 2 + (n + 1) / 2 := by
  simp only [evenPos, List.length_append, length_alt, List.length_take, List.length_drop, h]
  omega

theorem length_oddPos {P : List Nat} {m n : Nat} (h : P.length = m + n) :
    (oddPos P m).length = m / 2 + n / 2 := by
  simp only [oddPos, List.length_append, length_alt, List.length_tail, List.length_take, List.length_drop, h]
  omega

theorem getD_evenPos {P : List Nat} {m n : Nat} (h : P.length = m + n) (a : Nat) :
    (evenPos P m).getD a 0 = P.getD (eIdx m a) 0 := by
  have hl : (alt (P.take m)).length = (m + 1) / 2 := by
    rw [length_alt, List.length_take, h]; omega
  unfold evenPos eIdx
  rw [getD_append, hl]
  by_cases ha : a < (m + 1) / 2
  · rw [ite_eq_left ha, ite_eq_left ha, getD_alt, getD_take, ite_eq_left (by omega)]
  · rw [ite_eq_right ha, ite_eq_right ha, getD_alt, getD_drop]

theorem getD_oddPos {P : List Nat} {m n : Nat} (h : P.length = m + n) (b : Nat) :
    (oddPos P m).getD b 0 = P.getD (oIdx m b) 0 := by
  have hl : (alt (P.take m).tail).length = m / 2 := by
    rw [length_alt, List.length_tail, List.length_take, h]; omega
  unfold oddPos oIdx
  rw [getD_append, hl]
  by_cases hb : b < m / 2
  · rw [ite_eq_left hb, ite_eq_left hb, getD_alt, getD_tail, getD_take, ite_eq_left (by omega)]
  · rw [ite_eq_right hb, ite_eq_right hb, getD_alt, getD_tail, getD_drop]
    congr 1

/-! ## Comparators on positions -/

/-- One comparator on the positions `p.1 < p.2`: the minimum to `p.1`, the maximum to `p.2`. -/
def cmpAt (p : Nat × Nat) (v : Nat → Nat) : Nat → Nat :=
  fun k => if k = p.1 then min (v p.1) (v p.2) else if k = p.2 then max (v p.1) (v p.2) else v k

def evalP (ps : List (Nat × Nat)) (v : Nat → Nat) : Nat → Nat := ps.foldl (fun w p => cmpAt p w) v

theorem evalP_nil (v : Nat → Nat) : evalP [] v = v := rfl

theorem evalP_append (l₁ l₂ : List (Nat × Nat)) (v : Nat → Nat) :
    evalP (l₁ ++ l₂) v = evalP l₂ (evalP l₁ v) := by
  simp only [evalP, List.foldl_append]

theorem evalP_cons (p : Nat × Nat) (l : List (Nat × Nat)) (v : Nat → Nat) :
    evalP (p :: l) v = evalP l (cmpAt p v) := rfl

/-- `P` is strictly increasing on its first `L` entries. -/
def IncOn (P : List Nat) (L : Nat) : Prop := ∀ a b, a < b → b < L → P.getD a 0 < P.getD b 0

theorem incOn_inj {P : List Nat} {L : Nat} (h : IncOn P L) {a b : Nat} (ha : a < L) (hb : b < L)
    (e : P.getD a 0 = P.getD b 0) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := h a b hab hb; omega
  · exact hab
  · have := h b a hab ha; omega

/-! ## 0-1 values -/

/-- `1` if `p` holds, else `0`. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem ind_min (p q : Prop) [Decidable p] [Decidable q] : min (ind p) (ind q) = ind (p ∧ q) := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ind_max (p q : Prop) [Decidable p] [Decidable q] : max (ind p) (ind q) = ind (p ∨ q) := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by
  unfold ind
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

/-! ## The last layer -/

/-- The value at index `k` after the last layer `(2t+1, 2t+2)`, `t < T`, from the values `f` before it. -/
def layerVal (T : Nat) (f : Nat → Nat) (k : Nat) : Nat :=
  if k % 2 = 1 ∧ k + 1 ≤ 2 * T then min (f k) (f (k + 1))
  else if k % 2 = 0 ∧ 1 ≤ k ∧ k ≤ 2 * T then max (f (k - 1)) (f k)
  else f k

theorem layerVal_succ (T : Nat) (f : Nat → Nat) (k : Nat) (h1 : k ≠ 2 * T + 1) (h2 : k ≠ 2 * T + 2) :
    layerVal (T + 1) f k = layerVal T f k := by
  unfold layerVal
  by_cases c1 : k % 2 = 1 ∧ k + 1 ≤ 2 * T
  · rw [ite_eq_left (by omega), ite_eq_left c1]
  · rw [ite_eq_right (by omega), ite_eq_right c1]
    by_cases c2 : k % 2 = 0 ∧ 1 ≤ k ∧ k ≤ 2 * T
    · rw [ite_eq_left (by omega), ite_eq_left c2]
    · rw [ite_eq_right (by omega), ite_eq_right c2]

theorem layerVal_congr {T L k : Nat} {f g : Nat → Nat} (hfg : ∀ i, i < L → f i = g i) (hk : k < L)
    (hT : 2 * T + 1 ≤ L) : layerVal T f k = layerVal T g k := by
  unfold layerVal
  by_cases c1 : k % 2 = 1 ∧ k + 1 ≤ 2 * T
  · rw [ite_eq_left c1, ite_eq_left c1, hfg k hk, hfg (k + 1) (by omega)]
  · rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : k % 2 = 0 ∧ 1 ≤ k ∧ k ≤ 2 * T
    · rw [ite_eq_left c2, ite_eq_left c2, hfg (k - 1) (by omega), hfg k hk]
    · rw [ite_eq_right c2, ite_eq_right c2, hfg k hk]

/-- The last layer: comparators `(P[2t+1], P[2t+2])` for `t < T`. -/
def lastLayer (P : List Nat) (T : Nat) : List (Nat × Nat) :=
  (List.range T).map (fun t => (P.getD (2 * t + 1) 0, P.getD (2 * t + 2) 0))

theorem lastLayer_eval (P : List Nat) (L : Nat) (hP : IncOn P L) (v : Nat → Nat) :
    ∀ T, 2 * T + 1 ≤ L →
      (∀ k, k < L → evalP (lastLayer P T) v (P.getD k 0) = layerVal T (fun i => v (P.getD i 0)) k) ∧
      (∀ x, (∀ k, k < L → P.getD k 0 ≠ x) → evalP (lastLayer P T) v x = v x) := by
  intro T
  induction T with
  | zero =>
    intro _
    refine ⟨fun k _ => ?_, fun x _ => rfl⟩
    unfold layerVal
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  | succ T ih =>
    intro hT
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have e : lastLayer P (T + 1) = lastLayer P T ++ [(P.getD (2 * T + 1) 0, P.getD (2 * T + 2) 0)] := by
      simp [lastLayer, List.range_succ]
    have w1 : evalP (lastLayer P T) v (P.getD (2 * T + 1) 0) = v (P.getD (2 * T + 1) 0) := by
      rw [ih1 _ (by omega)]; unfold layerVal; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have w2 : evalP (lastLayer P T) v (P.getD (2 * T + 2) 0) = v (P.getD (2 * T + 2) 0) := by
      rw [ih1 _ (by omega)]; unfold layerVal; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e, evalP_append, evalP_cons, evalP_nil]
    refine ⟨fun k hk => ?_, fun x hx => ?_⟩
    · unfold cmpAt
      dsimp only
      by_cases k1 : k = 2 * T + 1
      · subst k1
        rw [ite_eq_left rfl, w1, w2]
        unfold layerVal
        rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (fun h => k1 (incOn_inj hP hk (by omega) h))]
        by_cases k2 : k = 2 * T + 2
        · subst k2
          rw [ite_eq_left rfl, w1, w2]
          unfold layerVal
          rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * T + 2 - 1 = 2 * T + 1 by omega]
        · rw [ite_eq_right (fun h => k2 (incOn_inj hP hk (by omega) h)), ih1 k hk, layerVal_succ T _ k k1 k2]
    · unfold cmpAt
      dsimp only
      rw [ite_eq_right (fun h => hx _ (by omega) h.symm), ite_eq_right (fun h => hx _ (by omega) h.symm),
        ih2 x hx]

/-! ## The index arithmetic of the last layer -/

/-- The rank of index `k` among the indices of its merge. -/
def rE (m k : Nat) : Nat := if k < m then k / 2 else (m + 1) / 2 + (k - m) / 2
def rO (m k : Nat) : Nat := if k < m then k / 2 else m / 2 + (k - m) / 2

/-- The value at index `k` after the two recursive merges, which leave `zE` and `zO` zeros in front. Index `k`
belongs to the even merge when it has an even offset in its chain. -/
def vR (m zE zO k : Nat) : Nat :=
  if (k < m ∧ k % 2 = 0) ∨ (m ≤ k ∧ (k - m) % 2 = 0) then ind (zE ≤ rE m k) else ind (zO ≤ rO m k)

theorem vR_odd (m zE zO j : Nat) (hj : 1 ≤ j) :
    vR m zE zO (2 * j - 1) = if m % 2 = 1 ∧ m ≤ 2 * j - 1 then ind (zE ≤ j) else ind (zO + 1 ≤ j) := by
  unfold vR rE rO
  by_cases hc : m % 2 = 1 ∧ m ≤ 2 * j - 1
  · rw [ite_eq_left hc, ite_eq_left (by omega), ite_eq_right (by omega)]
    exact ind_congr (by omega)
  · rw [ite_eq_right hc, ite_eq_right (by omega)]
    by_cases h2 : 2 * j - 1 < m
    · rw [ite_eq_left h2]; exact ind_congr (by omega)
    · rw [ite_eq_right h2]; exact ind_congr (by omega)

theorem vR_even (m zE zO j : Nat) (hj : 1 ≤ j) :
    vR m zE zO (2 * j) = if m % 2 = 1 ∧ m ≤ 2 * j - 1 then ind (zO + 1 ≤ j) else ind (zE ≤ j) := by
  unfold vR rE rO
  by_cases hc : m % 2 = 1 ∧ m ≤ 2 * j - 1
  · rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ind_congr (by omega)
  · rw [ite_eq_right hc, ite_eq_left (by omega)]
    by_cases h2 : 2 * j < m
    · rw [ite_eq_left h2]; exact ind_congr (by omega)
    · rw [ite_eq_right h2]; exact ind_congr (by omega)

theorem vR_zero (m zE zO : Nat) (hm : 1 ≤ m) : vR m zE zO 0 = ind (zE ≤ 0) := by
  unfold vR rE
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- With `a` and `b` zeros in the two chains, the even merge has `⌈a/2⌉ + ⌈b/2⌉` zeros and the odd merge
`⌊a/2⌋ + ⌊b/2⌋`; after the last layer, index `k` holds a one exactly when `k ≥ a + b`. -/
theorem final_ok (m n a b k : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (ha : a ≤ m) (hb : b ≤ n) (hk : k < m + n) :
    layerVal ((m + n - 1) / 2) (vR m ((a + 1) / 2 + (b + 1) / 2) (a / 2 + b / 2)) k = ind (a + b ≤ k) := by
  generalize hzE : (a + 1) / 2 + (b + 1) / 2 = zE
  generalize hzO : a / 2 + b / 2 = zO
  unfold layerVal
  by_cases h1 : k % 2 = 1 ∧ k + 1 ≤ 2 * ((m + n - 1) / 2)
  · rw [ite_eq_left h1]
    obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ k = 2 * j - 1 := ⟨(k + 1) / 2, by omega, by omega⟩
    rw [show 2 * j - 1 + 1 = 2 * j by omega, vR_odd m zE zO j hj, vR_even m zE zO j hj]
    by_cases hc : m % 2 = 1 ∧ m ≤ 2 * j - 1
    · rw [ite_eq_left hc, ite_eq_left hc, ind_min]
      exact ind_congr (by omega)
    · rw [ite_eq_right hc, ite_eq_right hc, ind_min]
      exact ind_congr (by omega)
  · rw [ite_eq_right h1]
    by_cases h2 : k % 2 = 0 ∧ 1 ≤ k ∧ k ≤ 2 * ((m + n - 1) / 2)
    · rw [ite_eq_left h2]
      obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ k = 2 * j := ⟨k / 2, by omega, by omega⟩
      rw [vR_odd m zE zO j hj, vR_even m zE zO j hj]
      by_cases hc : m % 2 = 1 ∧ m ≤ 2 * j - 1
      · rw [ite_eq_left hc, ite_eq_left hc, ind_max]
        exact ind_congr (by omega)
      · rw [ite_eq_right hc, ite_eq_right hc, ind_max]
        exact ind_congr (by omega)
    · rw [ite_eq_right h2]
      by_cases hk0 : k = 0
      · subst hk0
        rw [vR_zero m zE zO hm]
        exact ind_congr (by omega)
      · obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ k = 2 * j - 1 := ⟨(k + 1) / 2, by omega, by omega⟩
        rw [vR_odd m zE zO j hj]
        by_cases hc : m % 2 = 1 ∧ m ≤ 2 * j - 1
        · rw [ite_eq_left hc]; exact ind_congr (by omega)
        · rw [ite_eq_right hc]; exact ind_congr (by omega)

/-! ## The induction on the recursion of the network -/

/-- `v` is the grid input `(i, j)` along `P`: the chain on the first `m` positions has ones on its last `i`, the chain
on the next `n` positions on its last `j`. -/
def GridAlong (P : List Nat) (m n i j : Nat) (v : Nat → Nat) : Prop :=
  (∀ k, k < m → v (P.getD k 0) = ind (m ≤ k + i)) ∧ (∀ k, k < n → v (P.getD (m + k) 0) = ind (n ≤ k + j))

theorem oddEven_split (fuel : Nat) (P : List Nat) (m n : Nat) (h0 : ¬(m = 0 ∨ n = 0)) (h11 : ¬(m = 1 ∧ n = 1)) :
    oddEven (fuel + 1) P m n = oddEven fuel (evenPos P m) ((m + 1) / 2) ((n + 1) / 2) ++
      oddEven fuel (oddPos P m) (m / 2) (n / 2) ++ lastLayer P ((m + n - 1) / 2) := by
  rw [oddEven, ite_eq_right h0, ite_eq_right h11]
  rfl

theorem oddEven_grid : ∀ (fuel : Nat) (P : List Nat) (m n i j : Nat) (v : Nat → Nat),
    m + n ≤ fuel → P.length = m + n → IncOn P (m + n) → i ≤ m → j ≤ n → GridAlong P m n i j v →
    (∀ k, k < m + n → evalP (oddEven fuel P m n) v (P.getD k 0) = ind (m + n ≤ k + (i + j))) ∧
    (∀ x, (∀ k, k < m + n → P.getD k 0 ≠ x) → evalP (oddEven fuel P m n) v x = v x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro P m n i j v hf _ _ _ _ _
    exact ⟨fun k hk => absurd hk (by omega), fun x _ => rfl⟩
  | succ fuel ih =>
    intro P m n i j v hf hl hP hi hj hg
    by_cases h0 : m = 0 ∨ n = 0
    · rw [oddEven, ite_eq_left h0]
      refine ⟨fun k hk => ?_, fun x _ => rfl⟩
      rw [evalP_nil]
      rcases h0 with h0 | h0
      · subst h0
        have := hg.2 k (by omega)
        rw [Nat.zero_add] at this
        rw [this]
        exact ind_congr (by omega)
      · subst h0
        rw [hg.1 k (by omega)]
        exact ind_congr (by omega)
    · by_cases h11 : m = 1 ∧ n = 1
      · obtain ⟨rfl, rfl⟩ := h11
        rw [oddEven, ite_eq_right h0, ite_eq_left (by omega), evalP_cons, evalP_nil]
        have h01 : P.getD 0 0 < P.getD 1 0 := hP 0 1 (by omega) (by omega)
        have v0 := hg.1 0 (by omega)
        have v1 := hg.2 0 (by omega)
        rw [Nat.add_zero] at v1
        refine ⟨fun k hk => ?_, fun x hx => ?_⟩
        · unfold cmpAt
          dsimp only
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · rw [ite_eq_left rfl, v0, v1, ind_min]
            exact ind_congr (by omega)
          · rw [ite_eq_right (by omega), ite_eq_left rfl, v0, v1, ind_max]
            exact ind_congr (by omega)
        · unfold cmpAt
          dsimp only
          rw [ite_eq_right (fun h => hx 0 (by omega) h.symm), ite_eq_right (fun h => hx 1 (by omega) h.symm)]
      · have hm : 1 ≤ m := by omega
        have hn : 1 ≤ n := by omega
        rw [oddEven_split fuel P m n h0 h11, evalP_append, evalP_append]
        have gE := getD_evenPos hl
        have gO := getD_oddPos hl
        have eIdx_lt : ∀ a, a < (m + 1) / 2 + (n + 1) / 2 → eIdx m a < m + n := by
          intro a ha; unfold eIdx; split <;> omega
        have oIdx_lt : ∀ b, b < m / 2 + n / 2 → oIdx m b < m + n := by
          intro b hb; unfold oIdx; split <;> omega
        -- the even merge
        have incE : IncOn (evenPos P m) ((m + 1) / 2 + (n + 1) / 2) := by
          intro a b hab hb
          rw [gE, gE]
          apply hP _ _ _ (eIdx_lt b hb)
          unfold eIdx; split <;> split <;> omega
        have gridE : GridAlong (evenPos P m) ((m + 1) / 2) ((n + 1) / 2) ((m + 1) / 2 - (m - i + 1) / 2)
            ((n + 1) / 2 - (n - j + 1) / 2) v := by
          constructor
          · intro k hk
            rw [gE, show eIdx m k = 2 * k by unfold eIdx; rw [ite_eq_left hk], hg.1 (2 * k) (by omega)]
            exact ind_congr (by omega)
          · intro k hk
            rw [gE, show eIdx m ((m + 1) / 2 + k) = m + 2 * k by unfold eIdx; rw [ite_eq_right (by omega)]; omega,
              hg.2 (2 * k) (by omega)]
            exact ind_congr (by omega)
        obtain ⟨hE1, hE2⟩ := ih (evenPos P m) ((m + 1) / 2) ((n + 1) / 2) _ _ v (by omega) (length_evenPos hl) incE
          (by omega) (by omega) gridE
        generalize hv1 : evalP (oddEven fuel (evenPos P m) ((m + 1) / 2) ((n + 1) / 2)) v = v1 at hE1 hE2 ⊢
        -- the entries of the two merges differ
        have hEO : ∀ a b, a < (m + 1) / 2 + (n + 1) / 2 → b < m / 2 + n / 2 →
            (evenPos P m).getD a 0 ≠ (oddPos P m).getD b 0 := by
          intro a b ha hb h
          rw [gE, gO] at h
          have := incOn_inj hP (eIdx_lt a ha) (oIdx_lt b hb) h
          unfold eIdx oIdx at this
          split at this <;> split at this <;> omega
        -- the odd merge
        have incO : IncOn (oddPos P m) (m / 2 + n / 2) := by
          intro a b hab hb
          rw [gO, gO]
          apply hP _ _ _ (oIdx_lt b hb)
          unfold oIdx; split <;> split <;> omega
        have gridO : GridAlong (oddPos P m) (m / 2) (n / 2) (m / 2 - (m - i) / 2) (n / 2 - (n - j) / 2) v1 := by
          constructor
          · intro k hk
            rw [hE2 _ (fun a ha h => hEO a k ha (by omega) h), gO,
              show oIdx m k = 2 * k + 1 by unfold oIdx; rw [ite_eq_left hk], hg.1 (2 * k + 1) (by omega)]
            exact ind_congr (by omega)
          · intro k hk
            rw [hE2 _ (fun a ha h => hEO a (m / 2 + k) ha (by omega) h), gO,
              show oIdx m (m / 2 + k) = m + (2 * k + 1) by unfold oIdx; rw [ite_eq_right (by omega)]; omega,
              hg.2 (2 * k + 1) (by omega)]
            exact ind_congr (by omega)
        obtain ⟨hO1, hO2⟩ := ih (oddPos P m) (m / 2) (n / 2) _ _ v1 (by omega) (length_oddPos hl) incO
          (by omega) (by omega) gridO
        generalize hv2 : evalP (oddEven fuel (oddPos P m) (m / 2) (n / 2)) v1 = v2 at hO1 hO2 ⊢
        -- the values after the two merges
        have hv2P : ∀ k, k < m + n →
            v2 (P.getD k 0) = vR m ((m - i + 1) / 2 + (n - j + 1) / 2) ((m - i) / 2 + (n - j) / 2) k := by
          intro k hk
          unfold vR
          by_cases hk2 : (k < m ∧ k % 2 = 0) ∨ (m ≤ k ∧ (k - m) % 2 = 0)
          · rw [ite_eq_left hk2]
            have hr : rE m k < (m + 1) / 2 + (n + 1) / 2 := by unfold rE; split <;> omega
            have he : eIdx m (rE m k) = k := by
              unfold eIdx rE
              by_cases hkm : k < m
              · rw [ite_eq_left hkm, ite_eq_left (by omega)]; omega
              · rw [ite_eq_right hkm, ite_eq_right (by omega)]; omega
            have hpk : P.getD k 0 = (evenPos P m).getD (rE m k) 0 := by rw [gE, he]
            rw [hpk, hO2 _ (fun b hb h => hEO _ b hr hb h.symm), hE1 _ hr]
            exact ind_congr (by omega)
          · rw [ite_eq_right hk2]
            have hr : rO m k < m / 2 + n / 2 := by unfold rO; split <;> omega
            have ho : oIdx m (rO m k) = k := by
              unfold oIdx rO
              by_cases hkm : k < m
              · rw [ite_eq_left hkm, ite_eq_left (by omega)]; omega
              · rw [ite_eq_right hkm, ite_eq_right (by omega)]; omega
            have hpk : P.getD k 0 = (oddPos P m).getD (rO m k) 0 := by rw [gO, ho]
            rw [hpk, hO1 _ hr]
            exact ind_congr (by omega)
        -- the last layer
        have hT : 2 * ((m + n - 1) / 2) + 1 ≤ m + n := by omega
        obtain ⟨hL1, hL2⟩ := lastLayer_eval P (m + n) hP v2 ((m + n - 1) / 2) hT
        refine ⟨fun k hk => ?_, fun x hx => ?_⟩
        · rw [hL1 k hk, layerVal_congr hv2P hk hT, final_ok m n (m - i) (n - j) k hm hn (by omega) (by omega) hk]
          exact ind_congr (by omega)
        · rw [hL2 x hx, hO2 x (fun b hb h => hx (oIdx m b) (oIdx_lt b hb) (by rw [← gO b]; exact h)),
            hE2 x (fun a ha h => hx (eIdx m a) (eIdx_lt a ha) (by rw [← gE a]; exact h))]

/-! ## Batcher's network -/

theorem oddEven_pairs : ∀ (fuel : Nat) (P : List Nat) (m n : Nat), P.length = m + n →
    ∀ p ∈ oddEven fuel P m n, ∃ x y, x < y ∧ y < m + n ∧ p = (P.getD x 0, P.getD y 0) := by
  intro fuel
  induction fuel with
  | zero => intro P m n _ p hp; simp [oddEven] at hp
  | succ fuel ih =>
    intro P m n hl p hp
    by_cases h0 : m = 0 ∨ n = 0
    · rw [oddEven, ite_eq_left h0] at hp; simp at hp
    · by_cases h11 : m = 1 ∧ n = 1
      · rw [oddEven, ite_eq_right h0, ite_eq_left h11] at hp
        simp only [List.mem_singleton] at hp
        exact ⟨0, 1, by omega, by omega, hp⟩
      · rw [oddEven_split fuel P m n h0 h11] at hp
        simp only [List.mem_append] at hp
        rcases hp with (hp | hp) | hp
        · obtain ⟨x, y, hxy, hy, rfl⟩ := ih _ _ _ (length_evenPos hl) p hp
          refine ⟨eIdx m x, eIdx m y, ?_, ?_, by rw [getD_evenPos hl, getD_evenPos hl]⟩
          · unfold eIdx; split <;> split <;> omega
          · unfold eIdx; split <;> omega
        · obtain ⟨x, y, hxy, hy, rfl⟩ := ih _ _ _ (length_oddPos hl) p hp
          refine ⟨oIdx m x, oIdx m y, ?_, ?_, by rw [getD_oddPos hl, getD_oddPos hl]⟩
          · unfold oIdx; split <;> split <;> omega
          · unfold oIdx; split <;> omega
        · unfold lastLayer at hp
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
          have := List.mem_range.mp ht
          exact ⟨2 * t + 1, 2 * t + 2, by omega, by omega, rfl⟩

theorem mkNet_eval (N : Nat) : ∀ (ps : List (Nat × Nat)), (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < N) →
    ∀ v, Network.eval (mkNet N ps) v = evalP ps v
  | [], _, _ => rfl
  | (lo, hi) :: l, h, v => by
    have h1 : lo < hi ∧ hi < N := h (lo, hi) (by simp)
    rw [mkNet, dite_eq_left h1, Network.eval_cons, evalP_cons]
    have e : Comparator.apply ⟨lo, hi, h1.1, h1.2⟩ v = cmpAt (lo, hi) v := by
      funext k; unfold Comparator.apply cmpAt; rfl
    rw [e]
    exact mkNet_eval N l (fun p hp => h p (List.mem_cons.mpr (Or.inr hp))) _

theorem mkNet_length (N : Nat) : ∀ (ps : List (Nat × Nat)), (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < N) →
    (mkNet N ps).length = ps.length
  | [], _ => rfl
  | (lo, hi) :: l, h => by
    have h1 : lo < hi ∧ hi < N := h (lo, hi) (by simp)
    rw [mkNet, dite_eq_left h1, List.length_cons, List.length_cons,
      mkNet_length N l (fun p hp => h p (List.mem_cons.mpr (Or.inr hp)))]

theorem length_oddEven : ∀ (fuel : Nat) (P : List Nat) (m n : Nat), (oddEven fuel P m n).length = batcherC fuel m n
  | 0, _, _, _ => rfl
  | fuel + 1, P, m, n => by
    by_cases h0 : m = 0 ∨ n = 0
    · rw [oddEven, batcherC, ite_eq_left h0, ite_eq_left h0]
      try rfl
    · by_cases h11 : m = 1 ∧ n = 1
      · rw [oddEven, batcherC, ite_eq_right h0, ite_eq_right h0, ite_eq_left h11, ite_eq_left h11]
        try rfl
      · rw [oddEven_split fuel P m n h0 h11, batcherC, ite_eq_right h0, ite_eq_right h11, List.length_append,
          List.length_append, length_oddEven, length_oddEven, lastLayer, List.length_map, List.length_range]

theorem incOn_range (N : Nat) : IncOn (List.range N) N := by
  intro a b hab hb
  rw [getD_range (by omega), getD_range hb]
  exact hab

theorem batcher_valid (a b : Nat) :
    ∀ p ∈ oddEven (a + b) (List.range (a + b)) a b, p.1 < p.2 ∧ p.2 < a + b := by
  intro p hp
  obtain ⟨x, y, hxy, hy, rfl⟩ := oddEven_pairs _ _ a b List.length_range p hp
  rw [getD_range (by omega), getD_range hy]
  exact ⟨hxy, hy⟩

/-- Batcher's network for `(a, b)` has `batcherC (a + b) a b` comparators. -/
theorem batcher_length (a b : Nat) : (batcher a b).length = batcherC (a + b) a b := by
  unfold batcher
  rw [mkNet_length _ _ (batcher_valid a b), length_oddEven]

/-- Batcher's network for `(a, b)` merges, for all `a` and `b`. -/
theorem batcher_merges (a b : Nat) : Merges a b (batcher a b) := by
  apply merges_of_grid
  intro i j hi hj x y hxy hy
  have hg : GridAlong (List.range (a + b)) a b i j (u a b i j) := by
    constructor
    · intro k hk
      rw [getD_range (by omega)]
      unfold u ind
      rw [ite_eq_left hk]
    · intro k hk
      rw [getD_range (by omega)]
      have e : u a b i j (a + k) = ind (a + b ≤ a + k + j) := by
        unfold u ind
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [e]
      exact ind_congr (by omega)
  obtain ⟨h1, _⟩ := oddEven_grid (a + b) (List.range (a + b)) a b i j (u a b i j) (Nat.le_refl _)
    List.length_range (incOn_range _) hi hj hg
  unfold batcher
  rw [mkNet_eval _ _ (batcher_valid a b)]
  have hx := h1 x (by omega)
  have hy' := h1 y hy
  rw [getD_range (by omega)] at hx
  rw [getD_range hy] at hy'
  rw [hx, hy']
  unfold ind
  split <;> split <;> omega

end LTP.Closed.Bat
