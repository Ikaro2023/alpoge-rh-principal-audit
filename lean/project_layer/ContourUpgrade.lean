import AlpogeSimplified.ZetaAnalyticEngine
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.Perron
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.RectDoublePole
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LaurentAtOne
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.RectShiftOf
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.RiemannZetaNeZeroOfMemRectangle
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.IntegralEqIntervalIntegralAddCompl

/-! Fixed vertical-line Perron inversion for the specific ramp used by the short project. -/

open Complex Filter MeasureTheory Set Formalism.ZF
open scoped Topology
noncomputable section
namespace AlpogeContour

private abbrev pt (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

def StripEstimate (b C : ℝ) : Prop :=
  ∀ x t : ℝ, b ≤ x → x ≤ 2 → 3 ≤ |t| →
    ‖deriv riemannZeta (pt x t) / riemannZeta (pt x t)‖ ≤ C * (1 + Real.log (|t| + 2))

private theorem denom_ge (x t : ℝ) :
    |t| * |t| ≤ ‖pt x t‖ * ‖pt x t - 1‖ := by
  have h₁ := Complex.abs_im_le_norm (pt x t)
  have h₂ := Complex.abs_im_le_norm (pt x t - 1)
  simp [pt] at h₁ h₂
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)

private theorem kernel_bound {b C x t y : ℝ} (hC : 0 ≤ C) (hc : StripEstimate b C)
    (hx : b ≤ x) (hx2 : x ≤ 2) (ht : 3 ≤ |t|) (hy : 0 < y) :
    ‖Fy y (pt x t)‖ ≤ C * (1 + Real.log (|t| + 2)) * y^x / (|t| * |t|) := by
  rw [norm_perronIntegrand _ hy]
  have hre : (pt x t).re = x := by simp [pt]
  rw [hre]
  apply div_le_div₀
  · positivity [Real.log_nonneg (by linarith : 1 ≤ |t|+2)]
  · exact mul_le_mul_of_nonneg_right (hc x t hx hx2 ht) (Real.rpow_nonneg hy.le _)
  · have : 0 < |t| := by linarith
    positivity
  · exact denom_ge x t

private theorem majorant {u : ℝ} (hu : 3 ≤ u) :
    (1 + Real.log (u+2))/(u*u) ≤ 20*(1+u)^(-(3/2:ℝ)) := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 ≤ 1+u := by linarith
  have hp : 0 < 1+u := by linarith
  have hS : 1 ≤ Real.sqrt (1+u) := (Real.one_le_sqrt).mpr h1
  have hS₂ : Real.sqrt (u+2) ≤ 2 * Real.sqrt (1+u) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u+2), Real.sq_sqrt hp.le, Real.sqrt_nonneg (u+2)]
  have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ u+2) (by norm_num : 0 < (1/2 : ℝ))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hnum : 1 + Real.log (u+2) ≤ 5 * Real.sqrt (1+u) := by linarith
  have hid : (1+u)^(-(3/2:ℝ)) = Real.sqrt (1+u)/(1+u)^2 := by
    rw [show -(3/2:ℝ) = 1/2 - (2:ℕ) by norm_num, Real.rpow_sub hp,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hid]
  calc _ ≤ 5 * Real.sqrt (1+u)/(u*u) := by gcongr
       _ ≤ _ := by
         rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
         have hsq : (1+u)^2 ≤ 4*(u*u) := by nlinarith [sq_nonneg (u-1)]
         nlinarith [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (1+u))]

private theorem norm_weight_integrable {a b C : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hn : ∀ z : ℂ, a < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hC : 0 ≤ C) (hc : StripEstimate b C) :
    Integrable (fun t : ℝ => ‖Fy 1 (pt b t)‖) := by
  have hcont : Continuous (fun t : ℝ => Fy 1 (pt b t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hre : (pt b t).re = b := by simp [pt]
    have h₁ : pt b t ≠ 1 := fun h => (by rw [h] at hre; simp at hre; linarith)
    have h₀ : pt b t ≠ 0 := fun h => (by rw [h] at hre; simp at hre; linarith)
    apply ContinuousAt.comp (f := fun t : ℝ => pt b t)
      (rso_Fy_diff 1 one_pos h₀ h₁ (hn _ (by simpa [pt] using hab) h₁)).continuousAt
    unfold pt
    fun_prop
  have hmaj : Integrable (fun t : ℝ => (1+‖t‖)^(-(3/2:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  apply hcont.norm.locallyIntegrable.integrable_of_isBigO_cocompact (g := fun t : ℝ => (1+‖t‖)^(-(3/2:ℝ)))
  · apply Asymptotics.IsBigO.of_bound (C*20)
    have hev : ∀ᶠ t : ℝ in cocompact ℝ, 3 ≤ ‖t‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop 3
    filter_upwards [hev] with t ht
    rw [Real.norm_eq_abs] at ht
    have h := kernel_bound hC hc le_rfl (by linarith : b ≤ 2) ht zero_lt_one
    simp only [Real.one_rpow, mul_one] at h
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_eq_abs]
    calc _ ≤ _ := h
         _ = C*((1+Real.log (|t|+2))/(|t| * |t|)) := by ring
         _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (majorant ht) hC
  · exact hmaj.integrableAtFilter _

private theorem horizontal {b C y T v : ℝ} (hb : b ≤ 2) (hC : 0 ≤ C) (hc : StripEstimate b C)
    (hy : 1 ≤ y) (hT : 3 ≤ T) (hv : |v| = T) :
    ‖∫ x in b..2, Fy y (pt x v)‖ ≤ (C*2*y^2)*(2-b)/T := by
  have hpos : 0 < T := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := 2)
    (f := fun x : ℝ => Fy y (pt x v)) (C := (C*2*y^2)/T) (by
      intro x hx
      rw [Set.uIoc_of_le hb] at hx
      have hk := kernel_bound hC hc hx.1.le hx.2 (hv ▸ hT) (zero_lt_one.trans_le hy)
      rw [hv] at hk
      have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < T+2)
      have hp : y^x ≤ y^(2:ℕ) := by exact_mod_cast Real.rpow_le_rpow_of_exponent_le hy hx.2
      apply hk.trans
      calc _ ≤ C*(2*T)*y^2/(T*T) := by
             gcongr
             linarith
           _ = (C*2*y^2)/T := by field_simp)
  rw [abs_of_nonneg (sub_nonneg.mpr hb)] at h
  simpa only [div_mul_eq_mul_div] using h

/-- Shift a single contour to Re(s)=b after establishing nonvanishing to its left.
The constant is uniform in every y ≥ 1. -/
theorem bound_of_strip {a b C : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hn : ∀ z : ℂ, a < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hC : 0 ≤ C) (hc : StripEstimate b C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y → |AlpogeSimplified.ZetaEngine.Gz y| ≤ M*y^b := by
  let w := fun t : ℝ => ‖Fy 1 (pt b t)‖
  have hw : Integrable w := norm_weight_integrable ha hab hb hn hC hc
  have hM : 0 ≤ ∫ t, w t := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨3 + ∫ t, w t, by linarith, ?_⟩
  intro y hy
  have hy0 := zero_lt_one.trans_le hy
  have hb2 : b ≤ 2 := by linarith
  have hpow : 1 ≤ y^b := Real.one_le_rpow hy (by linarith)
  let f := fun t : ℝ => Fy y (pt 2 t)
  obtain ⟨hint, hper⟩ := perron_formula y hy 2 (by norm_num)
  have hlim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, f t) atTop (𝓝 (∫ t, f t)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨t₀, h₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) 1 one_pos)
  let T := max (max t₀ 3) ((C*2*y^2)*(2-b))
  have hT : 3 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTpos : 0 < T := by linarith
  have hE : ‖(∫ t, f t) - (∫ t in (-T)..T, f t)‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact (h₀ T ((le_max_left _ _).trans (le_max_left _ _))).le
  have hH (v : ℝ) (hv : |v| = T) : ‖∫ x in b..2, Fy y (pt x v)‖ ≤ 1 :=
    (horizontal hb2 hC hc hy hT hv).trans ((div_le_one hTpos).mpr (le_max_right _ _))
  have hL : ‖∫ t in (-T)..T, Fy y (pt b t)‖ ≤ y^b * ∫ t, w t := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc _ ≤ ∫ t in Ioc (-T) T, y^b * w t := by
           apply norm_integral_le_of_norm_le (hw.const_mul _).integrableOn
           apply Filter.Eventually.of_forall
           intro t
           dsimp only [w]
           rw [norm_perronIntegrand _ hy0, norm_perronIntegrand _ zero_lt_one, Real.one_rpow,
             mul_one, show (pt b t).re = b by simp [pt]]
           exact le_of_eq (by ring)
         _ ≤ ∫ t, y^b * w t := setIntegral_le_integral (hw.const_mul _)
           (Filter.Eventually.of_forall (fun t => mul_nonneg (zero_le_one.trans hpow) (norm_nonneg _)))
         _ = _ := integral_const_mul _ _
  have hr := rectangleShiftOfResidue rectangle_double_pole laurentExpansionAtOne y hy0 b 2 T
    (by linarith) hb (by norm_num) hTpos (fun z h _ _ hne => hn z (hab.trans_le h) hne)
  unfold rectInt at hr
  let left := ∫ t in (-T)..T, f t
  let err := (∫ t, f t) - left
  have hp : ((Formalism.Sz y : ℝ) : ℂ) = (1/(2*Real.pi):ℂ) * (left + err) := by
    simpa [left, err, f, pt] using hper
  have h := norm_sub_le_of_rectangle_identity _ _ left _ err _ _ hp hr
  have heq : ((AlpogeSimplified.ZetaEngine.Gz y : ℝ) : ℂ) = ((Formalism.Sz y : ℝ) : ℂ) -
      ((y:ℂ)*Real.log y - (1+Real.eulerMascheroniConstant)*y) := by
    unfold AlpogeSimplified.ZetaEngine.Gz Formalism.Sz
    push_cast
    ring
  have hnrm := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs] at hnrm
  rw [← hnrm] at h
  have hh₁ := hH (-T) (by rw [abs_neg, abs_of_pos hTpos])
  have hh₂ := hH T (abs_of_pos hTpos)
  have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  calc _ ≤ 2*Real.pi*|AlpogeSimplified.ZetaEngine.Gz y| :=
         le_mul_of_one_le_left (abs_nonneg _) hpi
       _ ≤ _ := h
       _ ≤ 1+1+1+y^b*(∫ t, w t) := add_le_add (add_le_add (add_le_add hE hh₁) hh₂) hL
       _ ≤ (3+∫ t, w t)*y^b := by nlinarith

end AlpogeContour
