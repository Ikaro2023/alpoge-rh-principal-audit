import PrincipalField
import Development.AutomorphicArithmetic.CharacterBoxes.Supply
import Development.AutomorphicArithmetic.CharacterBoxes.HostOfField
import Development.AutomorphicArithmetic.CoprimeRanks.AdmChi

open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC
open GlobalTheory.EX UpperTheory.Top HostParam.Seam

namespace PrincipalArithmetic

theorem hostOne (hV : VWinAt PChar.one 401) : HostExW (3 / 2) (GChi PChar.one).req := by
  intro eps heps heps'
  obtain ⟨J, hJ, hwin⟩ := pairsOne heps heps' hV QH.pairEx
  let C0 := max J (max ((Level.cyc PChar.one).o : ℝ) 8)
  have hCJ : J ≤ C0 := le_max_left _ _
  have hC1 := hJ.trans hCJ
  have hCo : ((Level.cyc PChar.one).o : ℝ) ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hCN : 8 ≤ C0 := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨CT2, C8, c6, Cb, x0A, hC8, hc6, hCb, hA⟩ := hostOfField eps C0 heps heps' hC1
  obtain ⟨x0B, hB⟩ := admissibleClassesTwistedChar eps heps heps'
  obtain ⟨x0T, hT⟩ := eventually_rank_le_rpow_of_lt_one_div_fiftytwo eps heps heps'
  obtain ⟨A, hLarge⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : 0 < eps / 5)).eventually_ge_atTop 5)
  let D := max 1 A
  have hD : 1 ≤ D := le_max_left _ _
  let x1 := max (max (max x0A x0B) x0T) (max (D ^ J) 5)
  have h1A : x0A ≤ x1 := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h1B : x0B ≤ x1 := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h1T : x0T ≤ x1 := (le_max_right _ _).trans (le_max_left _ _)
  have h1J : D ^ J ≤ x1 := (le_max_left _ _).trans (le_max_right _ _)
  have h1c : 4 < x1 := lt_of_lt_of_le (by norm_num : (4 : ℝ) < 5) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨CT2, C8, 4, c6, Cb, x1, le_trans hC1 hC8, by norm_num, hc6, hCb, ?_⟩
  refine ⟨⟨J, hJ, {x | ∃ Y q d e, UpperTheory.Top.WinDatum PChar.one eps J 1 x Y q d e}, hwin⟩, ?_⟩
  rintro s hs hx ⟨hsJ, Y, q, d, e, hW⟩
  have hx1 : 1 < s.x := s.one_lt_alt
  have hJ0 : 0 < J := by linarith
  have hYD : D ≤ Y := by
    calc D = (D ^ J) ^ (1 / J) := by rw [one_div, Real.rpow_rpow_inv (zero_le_one.trans hD) hJ0.ne']
         _ ≤ s.x ^ (1 / J) := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hD) _) (h1J.trans hx) (by positivity)
         _ ≤ Y := hW.lo
  have hY0 := zero_le_one.trans (hD.trans hYD)
  have hYK : 5 ≤ Y ^ (eps / 5) := hLarge Y ((le_max_right 1 A).trans hYD)
  obtain ⟨hHyp, hjac, -⟩ := UpperTheory.Top.pairHyp eps Y q d hW.good.pair
  have hq3 : q ≠ 3 := by
    intro hq
    have h1 := hW.good.pair.q_lo
    rw [hq] at h1
    push_cast at h1
    have h2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    linarith
  have he : 2 ≤ e := by
    have hx2 : 4 < s.x := h1c.trans_le hx
    have ha := Real.rpow_le_rpow_of_exponent_le hx1.le (show (1 : ℝ) ≤ 2 + 8 * eps by linarith)
    rw [Real.rpow_one] at ha
    have hn : s.x ^ (2 + 8 * eps) ≤ (2 : ℝ) ^ e := by simpa using hW.n_lo
    by_contra! h
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show e ≤ 1 by omega)
    norm_num at hh
    linarith
  have hjacb : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≤ ⌊Y ^ (eps / 5)⌋₊ → jacobiSym (-(d : ℤ)) p = 1 :=
    fun p hp hp2 hpb => hjac p hp hp2 ((Nat.cast_le.2 hpb).trans (Nat.floor_le (Real.rpow_nonneg hY0 _)))
  obtain ⟨φ, H0, hφe, hφord, hHq, hHd, hφo, hFR, hQSdvd, hQSle, hkept, hps, hker, htw⟩ :=
    fieldOne e he q d ⌊Y ^ (eps / 5)⌋₊ hHyp hq3 hjacb
  obtain ⟨R, h, hRV, hAdmR⟩ := hB s φ H0 hs (h1B.trans hx)
    (by rw [hφord, hs]; push_cast; simpa using hW.n_lo) (by rw [hφord, hs]; push_cast; simpa using hW.n_up)
  subst h
  have hnlo := hRV.n_lo
  rw [hs] at hnlo
  have hQS : (H0.QS : ℝ) ≤ C0 * R.n := by
    have hq' : (H0.QS : ℝ) ≤ 4 * R.toFrame.ord := by exact_mod_cast hQSle
    rw [hφord] at hq'
    push_cast at hq'
    have h5 : (2 : ℝ) ^ e ≤ 2 * s.x ^ (2 + 8 * eps) := by simpa using hW.n_up
    nlinarith [mul_le_mul_of_nonneg_right hCN (Nat.cast_nonneg R.n : (0 : ℝ) ≤ R.n)]
  obtain ⟨H, q0, hH, hCT, hGood, hSh⟩ := hA s R H0 1 Y hs (h1A.trans hx) hRV
    (by rw [hsJ]; exact hCJ) (by rw [hφo]; exact hCo) hQS one_pos
    (by exact_mod_cast hC1)
    (by rw [hφe, Nat.lcm_one_right]; exact hQSdvd) ⟨by rw [hsJ]; exact hW.lo, hW.up⟩
    (by rw [hHq, hHd]; exact hW.good) hFR hAdmR
  subst hH
  refine ⟨R, H, q0, hRV, hCT, hGood, ?_, ?_⟩
  · have hprime : ∀ l : ℕ, Nat.Prime l → l ∣ H.QS → l ∣ 2 * PChar.one.N := by
      intro l hl hlQ
      change l ∣ 2 * 1
      simpa using hl.dvd_of_dvd_pow (hlQ.trans hQSdvd)
    have hbd := UpperTheory.Top.boundedTw PChar.one R.toFrame H.toHostRaw eps Y s.x heps hx1.le hW.up htw hker.1 hprime
      (by rw [hHq, hHd]; exact hW.good)
    rw [hs] at hSh ⊢
    exact ⟨hφo, hkept, hps, hSh, hbd.1, hbd.2⟩
  · have hCF := UpperTheory.Top.isChiField PChar.one R.toFrame H.toHostRaw hker
    rw [hφe, hHq, hHd] at hCF
    have hv := hW.bound H.E hCF
    refine hv.mono ?_ (le_of_eq ?_)
    · apply Nat.le_floor
      exact hT s R hs (h1T.trans hx) hRV
    · rw [Formalism.BasicNotions.Scale.b, Formalism.BasicNotions.Scale.L, hs]

end PrincipalArithmetic
