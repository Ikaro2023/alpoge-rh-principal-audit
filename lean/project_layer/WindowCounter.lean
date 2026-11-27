import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval

namespace WindowCounter

/-- Three hits in a long modular orbit before the integer progression bound of 12.
The support diameter is 11, the modulus 89, and the scale parameter 2. -/
theorem wrapped_visit :
    4 * 2 * 11 < 89 ∧
    4 * 2 < addOrderOf (11 : ZMod 89) ∧
    11 / Nat.gcd 1 10 + 1 = 12 ∧
    3 ≤ ((Finset.Ico (-8 : ℤ) 2).filter (fun i =>
        i • (11 : ZMod 89) ∈ ({0, 1, 11} : Finset (ZMod 89)))).card := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  rw [show (11 : ZMod 89) = ((11 : ℕ) : ZMod 89) by rfl, ZMod.addOrderOf_coe 11 (by decide)]
  decide

#print axioms wrapped_visit
end WindowCounter
