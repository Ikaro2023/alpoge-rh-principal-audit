import AlpogeSimplified.Footnote7NoBehrend

namespace AlpogeFootnoteGeneral
open AlpogeSimplified.Footnote7

def digits : Finset ℕ := {0, 1, 2}

open Classical in
/-- The retained digits are an obstruction for every modulus above sixteen, including composite moduli. -/
theorem orbit_tests_without_noRel {n : ℕ} (hn : 17 ≤ n) :
    (∀ s ∈ digits, 4 * 2 * s < n) ∧
    (∀ u a h : ZMod n,
      (4 * 2 < addOrderOf h → ∀ i₀ : ℤ, ((Finset.Ico i₀ (i₀ + 2)).filter
        (fun i : ℤ => ∃ s ∈ digits, a + i • h = (s : ZMod n) + u)).card ≤ 2) ∧
      (addOrderOf h ≤ 4 * 2 →
        {x : ZMod n | (∃ i : ℤ, x = a + i • h) ∧ (∃ s ∈ digits, x = (s : ZMod n) + u)}.ncard ≤ 1)) ∧
    ¬ NoRel digits 2 := by
  classical
  have small (s : ℕ) (hs : s ∈ digits) : s ≤ 2 := by
    simp [digits] at hs
    omega
  refine ⟨fun s hs => by have := small s hs; omega, ?_, ?_⟩
  · intro u a h
    constructor
    · intro _ i
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    · intro hsmall
      let _ : NeZero n := ⟨by omega⟩
      let k := addOrderOf h
      have hk : 0 < k := addOrderOf_pos h
      have h8 : k ≤ 8 := hsmall
      have kill (i : ℤ) : k • (a + i • h) = k • a := by
        rw [smul_add, smul_comm k i h, (show k • h = 0 from addOrderOf_nsmul_eq_zero h), smul_zero, add_zero]
      rw [Set.ncard_le_one]
      rintro x ⟨⟨i, hi⟩, s, hs, hxs⟩ y ⟨⟨j, hj⟩, t, ht, hyt⟩
      have heq : k • ((s : ZMod n) + u) = k • ((t : ZMod n) + u) := by
        rw [← hxs, hi, kill i, ← hyt, hj, kill j]
      simp only [smul_add, nsmul_eq_mul, add_left_inj] at heq
      have elt : ∀ v ∈ digits, k * v < n := by
        intro v hv
        have := Nat.mul_le_mul h8 (small v hv)
        omega
      have eqNat : k * s = k * t := by
        have ez : ((k * s : ℕ) : ZMod n) = ((k * t : ℕ) : ZMod n) := by
          simpa only [Nat.cast_mul] using heq
        simpa only [ZMod.val_natCast_of_lt (elt s hs), ZMod.val_natCast_of_lt (elt t ht)]
          using congrArg ZMod.val ez
      have est : s = t := Nat.eq_of_mul_eq_mul_left hk eqNat
      simp only [hxs, hyt, est]
  · intro h
    have hbad := h 0 (by decide) 1 (by decide) 2 (by decide) (by decide) (by decide) (by decide)
      1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num at hbad

#print axioms orbit_tests_without_noRel
end AlpogeFootnoteGeneral
