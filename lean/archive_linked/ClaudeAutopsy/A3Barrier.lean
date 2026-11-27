import Formalism.SizeWindowBrackets.GrowthBoundGivesRiemannHypothesis
import Development.AbelianVarietyTheory.Definitions.GlobalTwisting.PairRowIffQdRows

/-!
# Machine-checked companions to the A3 (ψ = 1 scaling barrier) autopsy

* `growth_inequality_forces_m`: in the archive's final inequality engine
  (`Formalism.LFunctionChainParameters.ThickSetMeanBounds.GrowthSizeBound`, hypotheses `SizeWindows`),
  take the largest error `Err` that `SizeWindows` admits and the largest `Gx` the hypothesis
  inequality then permits.  The hypothesis inequality holds, and the conclusion
  `Gx ≤ x^(1/2 + (C+3)ε)` can only hold if `4 * x^(1/2 - 3ε) ≤ m`.
  So the chain length `m` cannot stay bounded: the gain is linear in `m` against an error `≈ x`.
* `rankVal_m_ge`, `rank_unbounded`: the archive's rank normalisation `RankVal` (the one fed to the
  principal-character host through `HostExW`) forces `m ≥ x^(1/4)`, hence no bound independent of `x`.
None of the statements involves the Dirichlet character.
-/

namespace ClaudeAutopsy

open Formalism.BasicNotions

/-- THE BARRIER.  With the extremal admissible error, the hypothesis of `GrowthSizeBound` holds,
and its conclusion forces `m ≥ 4 x^(1/2 - 3ε)`. -/
theorem growth_inequality_forces_m (C ε x : ℝ) (n nT nT2 m : ℕ) (b k : ℝ)
    (hx : 1 < x) (hn : 0 < n) (hnT : 0 < nT) (hnT2 : 0 < nT2)
    (hle : nT2 ≤ n) (hm : 0 < m) (hb : 0 < b) (hk : 0 < k) :
    let aE : ℝ := 2 * x * b
    let Err : ℝ := x ^ (C * ε) * ((nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
      + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε)))))
    let Gx : ℝ := 4 * x ^ ((1 : ℝ) / 2 + ε) + Err / ((nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2))
    ((nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) * (Gx - 4 * x ^ ((1 : ℝ) / 2 + ε))
        ≤ Err + 2 * (nT : ℝ) * m * b / x) ∧
      (Gx ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) → 4 * x ^ ((1 : ℝ) / 2 - 3 * ε) ≤ (m : ℝ)) := by
  intro aE Err Gx
  have hx0 : 0 < x := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnTR : (0 : ℝ) < nT := by exact_mod_cast hnT
  have hnT2R : (0 : ℝ) < nT2 := by exact_mod_cast hnT2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hp1 : 0 < x ^ (C * ε) := Real.rpow_pos_of_pos hx0 _
  have hp2 : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hp3 : 0 < x ^ (-ε) := Real.rpow_pos_of_pos hx0 _
  have hp4 : 0 < x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_pos_of_pos hx0 _
  have hp5 : 0 < x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := Real.rpow_pos_of_pos hx0 _
  have haE : 0 < aE := by positivity
  set D : ℝ := (nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) with hDdef
  have hD : 0 < D := by positivity
  have hinner : 0 ≤ (m : ℝ) * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε)))) := by
    positivity
  have hfrac : (0 : ℝ) ≤ (m : ℝ) ^ 2 / k := by positivity
  have hE0 : 0 ≤ Err := by
    show 0 ≤ x ^ (C * ε) * ((nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
      + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε)))))
    have : 0 ≤ (nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k) := by positivity
    exact mul_nonneg hp1.le (by linarith)
  have hGD : (Gx - 4 * x ^ ((1 : ℝ) / 2 + ε)) * D = Err := by
    show (4 * x ^ ((1 : ℝ) / 2 + ε) + Err / D - 4 * x ^ ((1 : ℝ) / 2 + ε)) * D = Err
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hD.ne']
  constructor
  · have h0 : 0 ≤ 2 * (nT : ℝ) * m * b / x := by positivity
    have : D * (Gx - 4 * x ^ ((1 : ℝ) / 2 + ε)) = Err := by rw [mul_comm]; exact hGD
    rw [this]
    linarith
  · intro hG
    have h1 : x ^ (C * ε) * ((nT : ℝ) * aE) ≤ Err := by
      show x ^ (C * ε) * ((nT : ℝ) * aE) ≤ x ^ (C * ε) * ((nT : ℝ) * aE * (1 + (m : ℝ) ^ 2 / k)
        + m * ((2 * n) * m * b * x ^ ε + nT2 * k * b * x ^ ε / (n * (n * x ^ (-ε)))))
      apply mul_le_mul_of_nonneg_left _ hp1.le
      have hna : 0 ≤ (nT : ℝ) * aE := by positivity
      nlinarith [mul_nonneg hna hfrac]
    have h2 : D ≤ (nT : ℝ) * m * b / 2 := by
      have hr : (nT2 : ℝ) / n ≤ 1 := by
        rw [div_le_one hnR]
        exact_mod_cast hle
      have hnmb : 0 ≤ (nT : ℝ) * m * b := by positivity
      rw [hDdef]
      nlinarith
    have h3 : Err ≤ Gx * D := by
      have : Gx * D = 4 * x ^ ((1 : ℝ) / 2 + ε) * D + Err := by
        have := hGD
        linarith [this, sub_mul Gx (4 * x ^ ((1 : ℝ) / 2 + ε)) D]
      rw [this]
      have : 0 ≤ 4 * x ^ ((1 : ℝ) / 2 + ε) * D := by positivity
      linarith
    have h4 : Gx * D ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) * ((nT : ℝ) * m * b / 2) :=
      mul_le_mul hG h2 hD.le hp5.le
    have h5 : x ^ (C * ε) * ((nT : ℝ) * (2 * x * b)) ≤
        x ^ ((1 : ℝ) / 2 + (C + 3) * ε) * ((nT : ℝ) * m * b / 2) := le_trans h1 (le_trans h3 h4)
    have hnb : 0 < (nT : ℝ) * b := by positivity
    have h6 : 4 * (x ^ (C * ε) * x) ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) * m := by
      have e1 : x ^ (C * ε) * ((nT : ℝ) * (2 * x * b)) = ((nT : ℝ) * b) * (2 * (x ^ (C * ε) * x)) := by
        ring
      have e2 : x ^ ((1 : ℝ) / 2 + (C + 3) * ε) * ((nT : ℝ) * m * b / 2) =
          ((nT : ℝ) * b) * (x ^ ((1 : ℝ) / 2 + (C + 3) * ε) * m / 2) := by ring
      rw [e1, e2] at h5
      have := le_of_mul_le_mul_left h5 hnb
      linarith
    have e3 : x ^ (C * ε) * x = x ^ ((1 : ℝ) / 2 - 3 * ε) * x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by
      rw [← Real.rpow_add hx0]
      nth_rewrite 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    rw [e3] at h6
    have h7 : (4 * x ^ ((1 : ℝ) / 2 - 3 * ε)) * x ^ ((1 : ℝ) / 2 + (C + 3) * ε) ≤
        (m : ℝ) * x ^ ((1 : ℝ) / 2 + (C + 3) * ε) := by linarith
    exact le_of_mul_le_mul_right h7 hp5

/-- The same engine, read contrapositively on the archive's own Prop: any data admitted by
`SizeWindows` has `m ≥ x^(1/2 - ε)` BY HYPOTHESIS (ninth conjunct). -/
theorem sizeWindows_m (C ε x : ℝ) (n nT nT2 m : ℕ) (b k aE Err : ℝ)
    (h : Formalism.LFunctionChainParameters.ThickSetMeanBounds.SizeWindows C ε x n nT nT2 m b k aE Err) :
    x ^ ((1 : ℝ) / 2 - ε) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ ((1 : ℝ) / 2 + ε / 2) ∧ x * m ≤ k ∧
      x ^ (-ε) ≤ (nT2 : ℝ) / n := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, h11, h12, h13, -, -, -⟩ := h
  exact ⟨h11, h12, h13, h9⟩

/-- `RankVal` (the normalisation of the unitary-group ranks used for EVERY character, in particular
for `PChar.one` through `HostExW`) forces `m ≥ x^(1/4)`. -/
theorem rankVal_m_ge {s : Scale} {R : Ranks} (h : GlobalTheory.EX.RankVal s R) :
    s.x ^ ((1 : ℝ) / 4) ≤ (R.m : ℝ) := by
  have hx : 1 < s.x := s.one_lt_alt
  have hx0 : 0 < s.x := by linarith
  refine le_trans ?_ h.2.1.1
  have e : s.x * s.delta1 = s.x ^ (1 - s.eps / 8) := by
    unfold Scale.delta1
    rw [show (1 : ℝ) - s.eps / 8 = 1 + -(s.eps / 8) by ring, Real.rpow_add hx0, Real.rpow_one]
  rw [e, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
  apply Real.rpow_le_rpow_of_exponent_le hx.le
  have h1 := s.eps_lt
  have h2 := s.eps_pos
  linarith

/-- Likewise `k ≥ x^(9/2)` and the Galois-representation rank `nV = r + t ≥ k`. -/
theorem rankVal_k_ge {s : Scale} {R : Ranks} (h : GlobalTheory.EX.RankVal s R) :
    s.x ^ ((9 : ℝ) / 2) ≤ (R.k : ℝ) ∧ R.k ≤ R.nV := by
  have hx : 1 < s.x := s.one_lt_alt
  refine ⟨le_trans ?_ h.2.2.1.1, ?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le hx.le
    have h2 := s.eps_pos
    linarith
  · have h5 := R.rank_add_five_le
    have h2 := R.two_le_m
    unfold Ranks.nV Ranks.r
    omega

/-- No rank bound independent of `x`: for every `B` the chain length `m` exceeds `B` once
`x ≥ (|B| + 2)^4`. -/
theorem rank_unbounded (B : ℝ) :
    ∃ x₀ : ℝ, ∀ (s : Scale) (R : Ranks), x₀ ≤ s.x → GlobalTheory.EX.RankVal s R → B < (R.m : ℝ) := by
  refine ⟨(|B| + 2) ^ (4 : ℝ), fun s R hx h => ?_⟩
  have h1 := rankVal_m_ge h
  have hB : 0 < |B| + 2 := by positivity
  have h2 : (|B| + 2) = ((|B| + 2) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hB.le]
    norm_num
  have h3 : ((|B| + 2) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) ≤ s.x ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have h4 := le_abs_self B
  linarith

end ClaudeAutopsy

#print axioms ClaudeAutopsy.growth_inequality_forces_m
#print axioms ClaudeAutopsy.sizeWindows_m
#print axioms ClaudeAutopsy.rankVal_m_ge
#print axioms ClaudeAutopsy.rankVal_k_ge
#print axioms ClaudeAutopsy.rank_unbounded
