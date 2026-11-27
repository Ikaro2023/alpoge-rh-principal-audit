import AlpogeSimplified.ZetaAnalyticEngine
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LogDerivBound
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaGrowth
import Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaInvBound
import Mathlib.Tactic

open Complex Metric
noncomputable section

namespace AlpogeAudit

private theorem logDerivOnInnerDisk {f : ℂ → ℂ} {z₀ z : ℂ} {R d M : ℝ}
    (hd : 0 < d) (hz : dist z z₀ + 2 * d ≤ R) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall z₀ R))
    (hne : ∀ w ∈ closedBall z₀ R, f w ≠ 0)
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M * ‖f z₀‖) :
    ‖deriv f z / f z‖ ≤ (2 * R / d / d) * (1 + Real.log M) := by
  have hR : 0 < R := by linarith [dist_nonneg (x := z) (y := z₀)]
  obtain ⟨g, hg0, hgd, hgf⟩ := Formalism.ZF.zflb_exists_log (hf.mono ball_subset_closedBall)
    (fun w hw => hne w (ball_subset_closedBall hw))
  have hf0 : 0 < ‖f z₀‖ := norm_pos_iff.2 (hne z₀ (mem_closedBall_self hR.le))
  let A := 1 + Real.log M
  have hA : 0 < A := by dsimp [A]; linarith [Real.log_nonneg hM]
  have hre (w : ℂ) (hw : w ∈ ball z₀ R) : (g w).re ≤ A := by
    have h1 := hbound w (ball_subset_closedBall hw)
    rw [hgf w hw, norm_mul, Complex.norm_exp, mul_comm M] at h1
    have h2 := (mul_le_mul_iff_right₀ hf0).mp h1
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    dsimp [A]
    linarith
  have hshift (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) : z₀ + v ∈ ball z₀ R := by
    simpa [mem_ball, dist_eq_norm] using hv
  have hdiff₀ : DifferentiableOn ℂ (fun v => g (z₀ + v)) (ball 0 R) := by
    intro v hv
    exact ((hgd _ (hshift v hv)).differentiableAt.comp v
      (differentiableAt_id.const_add z₀)).differentiableWithinAt
  have hmaps : Set.MapsTo (fun v => g (z₀ + v)) (ball 0 R) {w | w.re ≤ A} :=
    fun v hv => hre _ (hshift v hv)
  have hsub (w : ℂ) (hw : w ∈ closedBall z d) : dist w z₀ ≤ R - d := by
    have h1 : dist w z ≤ d := hw
    linarith [dist_triangle w z z₀]
  have hdiff : DiffContOnCl ℂ g (ball z d) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hd.ne']
    intro w hw
    exact (hgd w (mem_ball.mpr (by linarith [hsub w hw]))).differentiableAt.differentiableWithinAt
  have hcircle (w : ℂ) (hw : w ∈ sphere z d) : ‖g w‖ ≤ 2 * A * R / d := by
    have ha := hsub w (sphere_subset_closedBall hw)
    obtain ⟨u, rfl⟩ : ∃ u, w = z₀ + u := ⟨w - z₀, by ring⟩
    rw [dist_eq_norm, add_sub_cancel_left] at ha
    have hu : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    calc
      ‖g (z₀ + u)‖ ≤ 2 * A * ‖u‖ / (R - ‖u‖) :=
        Complex.borelCaratheodory_zero hA hdiff₀ hmaps hR hu (by simpa using hg0)
      _ ≤ 2 * A * R / (R - ‖u‖) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : ‖u‖ ≤ R) (by positivity)) (by linarith)
      _ ≤ 2 * A * R / d :=
        div_le_div_of_nonneg_left (by positivity) hd (by linarith)
  have hdz := norm_deriv_le_of_forall_mem_sphere_norm_le hd hdiff hcircle
  have hzmem : z ∈ ball z₀ R := mem_ball.mpr (by linarith)
  rw [(hgd z hzmem).deriv] at hdz
  calc
    ‖deriv f z / f z‖ ≤ 2 * A * R / d / d := hdz
    _ = _ := by dsimp [A]; ring

/-- In each closed interior strip, the logarithmic derivative of zeta has
logarithmic growth, provided the wider open strip is zero-free. -/
theorem logDeriv_fixed_strip
    (hg : ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ * (1 + 1 / s.re))
    (hi : ∀ s : ℂ, 1 < s.re → ‖riemannZeta s‖⁻¹ ≤ s.re / (s.re - 1))
    {α b : ℝ} (hα : 1/2 < α) (hab : α < b) (hb : b < 1)
    (hz : ∀ s : ℂ, α < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, b ≤ σ → σ ≤ 2 → 3 ≤ |t| →
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + Real.log (|t| + 2)) := by
  let d := (b - α) / 4
  let R := 2 - (α + b) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hR : 0 < R := by dsimp [R]; linarith
  have hR' : R < 2 := by dsimp [R]; linarith
  let K := 2 * R / d / d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨K * (1 + Real.log 16), by positivity, ?_⟩
  intro σ t hσ hσ' ht
  let z₀ := (2 : ℂ) + (t : ℂ) * I
  let z := (σ : ℂ) + (t : ℂ) * I
  have hcoords : z₀.re = 2 ∧ z₀.im = t := by simp [z₀]
  have hdist : dist z z₀ = 2 - σ := by
    rw [dist_eq_norm]
    have hsub : z - z₀ = ((σ-2:ℝ) : ℂ) := by push_cast; dsimp [z,z₀]; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hzpos : dist z z₀ + 2*d ≤ R := by rw [hdist]; dsimp [d,R]; linarith
  have hball (w : ℂ) (hw : w ∈ closedBall z₀ R) :
      α < w.re ∧ 1 ≤ ‖w-1‖ ∧ ‖w‖ ≤ |t|+4 := by
    have hn : ‖w-z₀‖ ≤ R := by simpa [dist_eq_norm] using (mem_closedBall.mp hw)
    have hr := (Complex.abs_re_le_norm (w-z₀)).trans hn
    have him := (Complex.abs_im_le_norm (w-z₀)).trans hn
    rw [sub_re, hcoords.1] at hr
    rw [sub_im, hcoords.2] at him
    have hrt := (abs_le.mp hr).1
    have hiw : |t| ≤ |w.im| + |w.im-t| := by
      calc |t| = |w.im + (t-w.im)| := by congr 1; ring
           _ ≤ _ := by simpa [abs_sub_comm t w.im] using abs_add_le w.im (t-w.im)
    have hn1 : |w.im| ≤ ‖w-1‖ := by simpa using Complex.abs_im_le_norm (w-1)
    have hn0 : ‖z₀‖ ≤ 2 + |t| := by
      simpa [z₀, norm_mul] using norm_add_le (2:ℂ) ((t:ℂ)*I)
    refine ⟨?_, by linarith, ?_⟩
    · dsimp [R] at hrt
      linarith
    · calc ‖w‖ = ‖(w-z₀)+z₀‖ := by rw [sub_add_cancel]
           _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hneq (w : ℂ) (hw : w ∈ closedBall z₀ R) : w ≠ 1 := by
    have h := (hball w hw).2.1
    rintro rfl
    norm_num at h
  have hnz (w : ℂ) (hw : w ∈ closedBall z₀ R) : riemannZeta w ≠ 0 :=
    hz w (hball w hw).1 (hneq w hw)
  have hu : 1 ≤ |t|+2 := by linarith
  have hM : 1 ≤ 16 * (|t|+2) := by linarith
  have hc := hi z₀ (by rw [hcoords.1]; norm_num)
  rw [hcoords.1] at hc
  norm_num at hc
  have hcpos := norm_pos_iff.mpr (hnz z₀ (mem_closedBall_self hR.le))
  have hcl : 1 ≤ 2 * ‖riemannZeta z₀‖ := by
    calc 1 = ‖riemannZeta z₀‖⁻¹ * ‖riemannZeta z₀‖ := (inv_mul_cancel₀ hcpos.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_right hc hcpos.le
  have hbound (w : ℂ) (hw : w ∈ closedBall z₀ R) :
      ‖riemannZeta w‖ ≤ 16 * (|t|+2) * ‖riemannZeta z₀‖ := by
    obtain ⟨hr,hn,hn'⟩ := hball w hw
    have hrpos : 0 < w.re := by linarith
    have h1 : 1 / ‖w-1‖ ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have h2 : 1 / w.re ≤ 2 := (div_le_iff₀ hrpos).2 (by linarith)
    have h3 : ‖w‖ * (1 + 1 / w.re) ≤ (|t|+4)*3 := by
      calc ‖w‖ * (1 + 1 / w.re) ≤ ‖w‖ * 3 := by gcongr; linarith
           _ ≤ _ := by gcongr
    calc ‖riemannZeta w‖ ≤ _ := hg w hrpos (hneq w hw)
         _ ≤ 8 * (|t| + 2) := by linarith
         _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 8*(|t|+2) by positivity)
                                             (sub_nonneg.mpr hcl)]
  have hdif : DifferentiableOn ℂ riemannZeta (closedBall z₀ R) :=
    fun w hw => (differentiableAt_riemannZeta (hneq w hw)).differentiableWithinAt
  have hmain := logDerivOnInnerDisk hd hzpos hM hdif hnz hbound
  have hlog := Real.log_nonneg hu
  rw [Real.log_mul (by norm_num) (by linarith : |t|+2 ≠ 0)] at hmain
  calc ‖deriv riemannZeta z / riemannZeta z‖ ≤ K * (1 + (Real.log 16 + Real.log (|t| + 2))) := hmain
       _ ≤ K * ((1 + Real.log 16) * (1+Real.log (|t|+2))) := by
         apply mul_le_mul_of_nonneg_left _ hK
         nlinarith [mul_nonneg h16 hlog]
       _ = _ := by ring



/-- A family of one-sided windows at a single exponent suffices for this
fixed-strip logarithmic derivative estimate. -/
theorem logDeriv_fixed_strip_of_windows
    {α b Cw : ℝ} (hα : 1/2 < α) (hab : α < b) (hb : b < 1)
    (hw : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
      AlpogeSimplified.ZetaEngine.Gz y ≤ Cw * y ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, b ≤ σ → σ ≤ 2 → 3 ≤ |t| →
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + Real.log (|t| + 2)) := by
  apply logDeriv_fixed_strip Formalism.ZF.growthBound Formalism.ZF.zetaInvBound_statement hα hab hb
  exact AlpogeSimplified.ZetaEngine.zeta_zeroFree_of_windows (by linarith) (by linarith) hw

end AlpogeAudit

#print axioms AlpogeAudit.logDeriv_fixed_strip_of_windows
