import RWZ.GeneralASStokesContourFarIntegral

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology Interval
set_option maxHeartbeats 1800000

noncomputable def gascDown (ell:ℕ) (σ t:ℝ) (s:ℂ) : RadialState :=
  ((descentState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s t).1,
    (-s)*(descentState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s t).2)

/-- Actual two-row bound on the finite vertical segment over the SAME
AS disk. Derived from the convergent finite propagator; no high-R collar
cutoff or desired frequency-uniform endpoint bound is a premise. -/
theorem gasc_down_disk_bound (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    ∃ M:ℝ, 0<M ∧ ∀ s∈closedBall (waeAS ell) (1/8:ℝ), ∀t∈Icc 0 bankDerivativeHeight,
      ‖(gascDown ell σ t s).1‖≤M ∧ ‖(gascDown ell σ t s).2‖≤M := by
  have hg := gasc_gamma_ge_four ell hell
  have hcap : 0<gascGamma ell+1 := by linarith
  obtain ⟨F,hF,hfar⟩ := gasc_far_disk_bound ell hell
  have hball : closedBall (waeAS ell) (2*(1/16:ℝ)) ⊆ nonzeroFrequency := by
    intro s hs
    exact (gasc_disk_frequency ell hell (by norm_num at hs ⊢; exact hs)).2.2
  obtain ⟨K,hK,hb⟩ := descent_generator_disk_bound .axial ell hell
    (by norm_num : (0:ℝ)<1) bankDerivativeHeight hσ (by norm_num : (0:ℝ)<1/16) hball bankDerivativeHeight
  let L := Real.exp (K*bankDerivativeHeight)*F
  refine ⟨(gascGamma ell+1)*L,by dsimp [L]; positivity,?_⟩
  intro s hs t ht
  have hn := gasc_disk_frequency ell hell hs
  have hsn : 0<‖s‖ := by linarith [hn.1]
  have hfar0 := hfar σ 0 s hσ (by norm_num) hs
  norm_num only [neg_zero,zero_div,Real.exp_zero,mul_one] at hfar0
  have hstate : ‖farState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s‖≤F := by
    rw [farState,Prod.norm_def]
    apply max_le hfar0.1
    rw [norm_div,norm_neg]
    apply (div_le_iff₀ hsn).mpr
    change ‖gascFarPrime ell σ 0 s‖≤F*‖s‖
    nlinarith [hfar0.2]
  have hbc : s∈closedBall (waeAS ell) (2*(1/16:ℝ)) := by norm_num; exact hs
  have hu : t∈uIcc 0 bankDerivativeHeight := by rw [uIcc_of_le bank_derivative_height_positive.le]; exact ht
  have hP := strength_contour_propagator_bound
    (descent_generator_continuous .axial ell hell (by norm_num : (0:ℝ)<1) bankDerivativeHeight σ s)
    hK (hb s hbc) hu
  have hnorm : ‖descentState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s t‖≤L := by
    have h0 := (propagationSeries (descentGenerator .axial ell 1 bankDerivativeHeight σ s) t).le_opNorm
      (farState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s)
    change ‖descentState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s t‖ ≤ _ at h0
    have he : Real.exp (K*|t|)≤Real.exp (K*bankDerivativeHeight) := by
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 hK
    exact h0.trans (mul_le_mul (hP.trans he) hstate (norm_nonneg _) (Real.exp_pos _).le)
  have h0 := (norm_fst_le _).trans hnorm
  have h1 := (norm_snd_le _).trans hnorm
  change ‖(descentState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s t).1‖≤(gascGamma ell+1)*L ∧
    ‖(-s)*(descentState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s t).2‖≤(gascGamma ell+1)*L
  constructor
  · apply h0.trans
    exact le_mul_of_one_le_left (by dsimp [L]; positivity) (by linarith)
  · rw [norm_mul,norm_neg]
    exact mul_le_mul hn.2.1 h1 (norm_nonneg _) (by linarith)


end RWZ
