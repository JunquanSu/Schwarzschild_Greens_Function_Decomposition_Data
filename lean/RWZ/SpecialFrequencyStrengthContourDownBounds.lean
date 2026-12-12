import RWZ.SpecialFrequencyStrengthContourFarIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology Interval
set_option maxHeartbeats 2000000

noncomputable def strengthContourDown (σ t:ℝ) (s:ℂ) : RadialState :=
  ((descentState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t).1,
    (-s)*(descentState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t).2)

theorem strength_contour_propagator_bound {A:ℝ → RadialState →L[ℂ] RadialState}
    (hA:Continuous A) {K T t:ℝ} (hK:0≤K)
    (hb:∀u∈uIcc 0 T, ‖A u‖≤K) (ht:t∈uIcc 0 T) :
    ‖propagationSeries A t‖≤Real.exp (K*|t|) := by
  have hsum : HasSum (fun n:ℕ => (K*|t|)^n/(n.factorial:ℝ)) (Real.exp (K*|t|)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (K*|t|)
  calc
    _ ≤ ∑' n, ‖propagationTerm A n t‖ := by
      exact norm_tsum_le_tsum_norm (propagation_terms_summable hA t)
    _ ≤ ∑' n:ℕ, (K*|t|)^n/(n.factorial:ℝ) :=
      tsum_le_tsum (fun n => propagation_term_bound hA hK hb n t ht)
        (propagation_terms_summable hA t) hsum.summable
    _ = _ := hsum.tsum_eq

/-- Actual two-row bound on the finite vertical segment over the SAME
AS disk. Derived from the convergent finite propagator; no high-R collar
cutoff or desired frequency-uniform endpoint bound is a premise. -/
theorem strength_contour_down_disk_bound {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    ∃ M:ℝ, 0<M ∧ ∀ s∈closedBall (-4:ℂ) (1/8:ℝ), ∀t∈Icc 0 bankDerivativeHeight,
      ‖(strengthContourDown σ t s).1‖≤M ∧ ‖(strengthContourDown σ t s).2‖≤M := by
  obtain ⟨F,hF,hfar⟩ := strength_contour_far_disk_bound
  have hball : closedBall (-4:ℂ) (2*(1/16:ℝ)) ⊆ nonzeroFrequency := by
    intro s hs
    exact (strength_contour_disk_frequency (by norm_num at hs ⊢; exact hs)).2.2
  obtain ⟨K,hK,hb⟩ := descent_generator_disk_bound .axial 2 (by norm_num)
    (by norm_num : (0:ℝ)<1) bankDerivativeHeight hσ (by norm_num : (0:ℝ)<1/16) hball bankDerivativeHeight
  let L := Real.exp (K*bankDerivativeHeight)*F
  refine ⟨5*L,by dsimp [L]; positivity,?_⟩
  intro s hs t ht
  have hn := strength_contour_disk_frequency hs
  have hsn : 0<‖s‖ := by linarith [hn.1]
  have hfar0 := hfar σ 0 s hσ (by norm_num) hs
  norm_num only [neg_zero,zero_div,Real.exp_zero,mul_one] at hfar0
  have hstate : ‖farState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s‖≤F := by
    rw [farState,Prod.norm_def]
    apply max_le hfar0.1
    rw [norm_div,norm_neg]
    apply (div_le_iff₀ hsn).mpr
    change ‖strengthContourFarPrime σ 0 s‖≤F*‖s‖
    nlinarith [hfar0.2]
  have hbc : s∈closedBall (-4:ℂ) (2*(1/16:ℝ)) := by norm_num; exact hs
  have hu : t∈uIcc 0 bankDerivativeHeight := by rw [uIcc_of_le bank_derivative_height_positive.le]; exact ht
  have hP := strength_contour_propagator_bound
    (descent_generator_continuous .axial 2 (by norm_num) (by norm_num : (0:ℝ)<1) bankDerivativeHeight σ s)
    hK (hb s hbc) hu
  have hnorm : ‖descentState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t‖≤L := by
    have h0 := (propagationSeries (descentGenerator .axial 2 1 bankDerivativeHeight σ s) t).le_opNorm
      (farState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s)
    change ‖descentState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t‖ ≤ _ at h0
    have he : Real.exp (K*|t|)≤Real.exp (K*bankDerivativeHeight) := by
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 hK
    exact h0.trans (mul_le_mul (hP.trans he) hstate (norm_nonneg _) (Real.exp_pos _).le)
  have h0 := (norm_fst_le _).trans hnorm
  have h1 := (norm_snd_le _).trans hnorm
  change ‖(descentState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t).1‖≤5*L ∧
    ‖(-s)*(descentState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t).2‖≤5*L
  constructor
  · apply h0.trans
    dsimp [L]
    nlinarith [Real.exp_pos (K*bankDerivativeHeight)]
  · rw [norm_mul,norm_neg]
    exact mul_le_mul hn.2.1 h1 (norm_nonneg _) (by norm_num)

end RWZ
