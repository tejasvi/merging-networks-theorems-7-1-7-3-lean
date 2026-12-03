module

public import LTP.Potential

@[expose] public section

/-!
# The certificate checker (plain condition)

`allStairs a b` lists every nonincreasing list of length `a + 1` with entries in `0, …, b + 1`. The weights of a
certificate are a table `wt : Array Int` indexed by `code b t = Σ t_i (b+2)^i`; absent entries are 0.
`checkPlain` tests the plain condition on every ordered pair of staircases.

STATUS (2026-10-27 23:45Z): complete, no `sorry`.
-/

namespace LTP

/-- Nonincreasing lists of length `len`, every entry `≤ bound`. -/
def stairsFrom : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | len + 1, bound => (List.range (bound + 1)).flatMap (fun x => (stairsFrom len x).map (fun t => x :: t))

def allStairs (a b : Nat) : List (List Nat) := stairsFrom (a + 1) (b + 1)

/-- Base-`(b+2)` code of a staircase. -/
def code (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: t => x + (b + 2) * code b t

/-- The weight function of a table. -/
def wfun (b : Nat) (wt : Array Int) (t : List Nat) : Int := wt.getD (code b t) 0

def condOK (den : Int) (w : List Nat → Int) (f g : List Nat) : Bool :=
  comparable f g || decide (w (pmin f g) + w (pmax f g) - w f - w g ≤ den)

def checkPlain (a b : Nat) (den : Int) (wt : Array Int) : Bool :=
  (allStairs a b).all (fun f => (allStairs a b).all (fun g => condOK den (wfun b wt) f g))

theorem mem_stairsFrom : ∀ (t : List Nat) (len bound : Nat), t.length = len →
    (∀ x, t.head? = some x → x ≤ bound) → (∀ i, i + 1 < t.length → t[i+1]! ≤ t[i]!) →
    t ∈ stairsFrom len bound
  | [], len, bound, hl, _, _ => by
    simp at hl; subst hl; simp [stairsFrom]
  | x :: r, len, bound, hl, hh, ha => by
    simp at hl
    subst hl
    have hx : x ≤ bound := hh x rfl
    have hr : r ∈ stairsFrom r.length x := by
      apply mem_stairsFrom r r.length x rfl
      · intro y hy
        cases r with
        | nil => simp at hy
        | cons z r' =>
          simp at hy; subst hy
          have := ha 0 (by simp)
          simpa using this
      · intro i hi
        have := ha (i + 1) (by simp; omega)
        simpa using this
    simp only [stairsFrom, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨x, by omega, r, hr, rfl⟩

/-- Completeness of the enumeration. -/
theorem mem_allStairs {a b : Nat} {t : List Nat} (h : validStair a b t) : t ∈ allStairs a b := by
  obtain ⟨hl, hb, ha⟩ := h
  apply mem_stairsFrom t (a + 1) (b + 1) hl _ ha
  intro x hx
  exact hb x (List.mem_of_head? hx)

theorem checkPlain_sound {a b : Nat} {den : Int} {wt : Array Int} (h : checkPlain a b den wt = true) :
    CondPlain a b den (wfun b wt) := by
  intro f g hf hg hc
  have h1 := List.all_eq_true.mp h f (mem_allStairs hf)
  have h2 := List.all_eq_true.mp h1 g (mem_allStairs hg)
  unfold condOK at h2
  rw [hc, Bool.false_or] at h2
  exact of_decide_eq_true h2

/-- Build a weight table from (code, weight) pairs. -/
def mkTable (size : Nat) (entries : List (Nat × Int)) : Array Int :=
  entries.foldl (fun arr e => arr.set! e.1 e.2) (Array.replicate size 0)

/-- Value of a lowercase hex digit. -/
def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Read `k` hex digits. -/
def hexDigits : List Char → Nat → Nat → Nat × List Char
  | cs, 0, acc => (acc, cs)
  | [], _ + 1, acc => (acc, [])
  | c :: cs, k + 1, acc => hexDigits cs k (acc * 16 + hexVal c)

/-- Entries as 20 hex digits each: 8 for the code, 12 for the weight plus `2^44`. -/
def decodeAux : Nat → List Char → List (Nat × Int)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, cs@(_ :: _) =>
    let r1 := hexDigits cs 8 0
    let r2 := hexDigits r1.2 12 0
    (r1.1, (r2.1 : Int) - 2 ^ 44) :: decodeAux fuel r2.2

def decodeEntries (s : String) : List (Nat × Int) := decodeAux s.length s.toList

end LTP
