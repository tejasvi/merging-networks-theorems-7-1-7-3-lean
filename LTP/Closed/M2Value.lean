module

public import LTP.Closed.BatcherC
public import LTP.Closed.M2

@[expose] public section

/-!
# `M(2, n)` for every `n`

The theorem `M2_value` is copied from `LTP/Closed/Values.lean` of the Lean record, which also states `M(3, n)` for
`n ≥ 8` and `M(4, n)` for odd `n ≥ 3`, from modules not in this repository (the latter through compiled checks).
-/

namespace LTP.Closed

/-- `M(2, n) = ⌈3n/2⌉` for every `n`, also for general merging networks. -/
theorem M2_value (n : Nat) : MinMergeGen 2 n ((3 * n + 1) / 2) :=
  minMerge_iff_gen.mp ⟨M2.M2_lower n, by rw [← C_two]; exact upper 2 n⟩

end LTP.Closed
