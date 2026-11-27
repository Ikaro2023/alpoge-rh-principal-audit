import Formalism.SharpRestriction.LevelLetterCocycles.CrystallineMapLemmas
import Formalism.SharpRestriction.LevelLetterCocycles.AdmBoundsBOfAdm
import Formalism.SharpRestriction.LevelLetterCocycles.RepresentationCongruences.ArcBasic

/-!
# Chain II (Theorem B, alternating letters): formal K-relaxed target and its K = 2 instance

`ThmB` (archive) has two alternatives:
* alternating `up`  + no THREE consecutive thick letters  (bound with `h / l^2`)
* constant    `up`  + no `R` consecutive thick letters, ANY `R ≥ 1`  (bound with `R^2` factors)

`ThmBAltRun R` below is the alternating alternative with "three" replaced by `R`, with the
`R^2` loss shape that the archive itself uses in the constant-`up` alternative.
`thmBAltRun_three` shows that `R = 3` is exactly what the archive proves.
For `R ≥ 4` the archive contains no proof (its proof is a case split on arc length 1, 2, 3).
-/

noncomputable section

open Classical

namespace ClaudeAutopsy

open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
open Formalism.MainNotions.TruncatedSeriesCountingBounds

variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

/-- Alternating alternative of Theorem B with run length `< R` instead of `< 3`. -/
def ThmBAltRun (R : ℕ) (PD : PeriodData G Qp K₀ K B BdR) [Fintype (K →ₐ[Qp] LL)]
    (W : LocWach PD LL O v n) (C : ℝ) : Prop :=
  11 ≤ PD.p →
  ∀ (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b w S η m : ℕ) (up : ZMod n → Bool)
    (size Mi hi : ZMod n → ℕ),
    HidaSetting PD W T₁ T₂ F b w S η m up size Mi hi →
    20 * w ≤ b → 20 * η ≤ b → 20 * S ≤ b →
    (∃ i, ¬ Thick b η size i) →
    let l : ℕ := PD.p
    let h : ℕ := hB b w S η size
    let lg : ℝ := Real.logb l (2 * (h : ℝ))
    let band : ℝ := if Band l b S η size lg C then 1 else 0
    let r : ℝ := finrank LL T₂.V
    let e' : ℝ := eLift W T₁ Mi hi
    (∀ i, up (i + 1) ≠ up i) → (∀ i, ¬ ∀ t : ℕ, t < R → Thick b η size (i + t)) →
      ColLeR PD F (C * ((n : ℝ) + 1) * r * ((h : ℝ) / (l : ℝ) ^ 2 + ((w : ℝ) + η) / l +
        (R : ℝ) ^ 2 * (S + 1 + lg) + η * band) + C * n * m * (R : ℝ) ^ 2 * e')

/-- The archive's Theorem B gives the `R = 3` instance (with room to spare: the archive's bound
has no `R^2 = 9` factors). -/
theorem thmBAltRun_three (PD : PeriodData G Qp K₀ K B BdR) [Fintype (K →ₐ[Qp] LL)]
    (W : LocWach PD LL O v n) (C : ℝ) (hC : 0 ≤ C) (hTB : ThmB PD W C) : ThmBAltRun 3 PD W C := by
  intro hp T₁ T₂ F b w S η m up size Mi hi hS hw hη hS20 hnt
  intro l h lg band r e' halt hrun
  have key := (hTB hp T₁ T₂ F b w S η m up size Mi hi hS hw hη hS20 hnt).1 (fun i => ⟨halt i, by
    rintro ⟨h0, h1, h2⟩
    refine hrun i fun t ht => ?_
    interval_cases t
    · simpa using h0
    · simpa using h1
    · simpa using h2⟩)
  obtain ⟨mm, k, e1, e2, e3⟩ := key
  refine ⟨mm, k, e1, e2, le_trans e3 ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine mul_le_mul_of_nonneg_right ?_ hk0
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by
    have : 11 ≤ l := hp
    exact_mod_cast (by omega : 2 ≤ l)
  have hlg : 0 ≤ lg := by
    show 0 ≤ Real.logb (l : ℝ) (2 * (h : ℝ))
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · simp [h0]
    · apply Real.logb_nonneg (by linarith)
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hpos
      linarith
  have hr0 : (0 : ℝ) ≤ r := by
    show (0 : ℝ) ≤ ((finrank LL T₂.V : ℕ) : ℝ)
    exact Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e' := by
    show (0 : ℝ) ≤ ((eLift W T₁ Mi hi : ℕ) : ℝ)
    exact Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hA : 0 ≤ C * ((n : ℝ) + 1) * r := by positivity
  have hB' : 0 ≤ C * n * m := by positivity
  have h9 : ((3 : ℕ) : ℝ) ^ 2 = 9 := by norm_num
  rw [h9]
  have s1 : (S : ℝ) + 1 + lg ≤ 9 * ((S : ℝ) + 1 + lg) := by nlinarith
  have s2 : C * n * m * e' ≤ C * n * m * 9 * e' := by nlinarith [mul_nonneg hB' he0]
  have s3 : C * ((n : ℝ) + 1) * r * ((h : ℝ) / (l : ℝ) ^ 2 + ((w : ℝ) + η) / l + S + 1 + lg + η * band) ≤
      C * ((n : ℝ) + 1) * r * ((h : ℝ) / (l : ℝ) ^ 2 + ((w : ℝ) + η) / l + 9 * (S + 1 + lg) + η * band) := by
    apply mul_le_mul_of_nonneg_left _ hA
    linarith
  linarith

/-- For the record: under `Alt` every arc of the archive's arc decomposition has length at most 3
(this is the statement the whole proof of the alternating alternative rests on). -/
example := @Formalism.MainNotions.N.FrobeniusPowerSeries.arcBasic

end ClaudeAutopsy

#check @Formalism.MainNotions.N.FrobeniusPowerSeries.arcBasic
#print axioms ClaudeAutopsy.thmBAltRun_three
