import RWZ.LowFrequencyAmplitudeOrdered

namespace RWZ
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem low_frequency_amplitude_perturbation_continuous (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) : Continuous (lowFrequencyAmplitudePerturbation ell s) := by
  have hrho : Continuous (fun X => (exteriorRho X:ℂ)) := Complex.continuous_ofReal.comp exterior_rho_continuous
  have hr (X : ℝ) : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  have he : Continuous (fun X => lowFrequencyAmplitudeEnvelope ell s (exteriorRho X:ℂ)) := by
    unfold lowFrequencyAmplitudeEnvelope
    apply Continuous.div ((continuous_iff_continuousAt.mpr (fun z => ((lowFrequencyAmplitudeComplexPolynomial ell).hasDerivAt z).continuousAt)).comp (continuous_const.mul hrho)) (hrho.pow ell) (fun X => pow_ne_zero _ (hr X))
  have hn : Continuous (fun X => lowFrequencyAmplitudeResidualEnvelope ell s (exteriorRho X:ℂ)) := by
    unfold lowFrequencyAmplitudeResidualEnvelope
    apply Continuous.div ((continuous_iff_continuousAt.mpr (fun z => (((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).hasDerivAt z).continuousAt)).comp (continuous_const.mul hrho)) (hrho.pow ell) (fun X => pow_ne_zero _ (hr X))
  unfold lowFrequencyAmplitudePerturbation lowFrequencyAmplitudeF
  exact ((continuous_const.sub (continuous_const.div hrho hr)).div (hrho.pow 3)
    (fun X => pow_ne_zero _ (hr X))).mul (hn.div he (fun X => low_frequency_amplitude_envelope_ne_zero ell hs
      (lt_trans zero_lt_one (exterior_rho_gt_one X))))

noncomputable def lowFrequencyAmplitudePrimitive (ell : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  ∫ Z in (0:ℝ)..X, ((lowFrequencyAmplitudeReference ell s Z)^2)⁻¹

theorem low_frequency_amplitude_primitive_continuous (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) : Continuous (lowFrequencyAmplitudePrimitive ell s) := by
  have hm : Continuous (lowFrequencyAmplitudeReference ell s) := continuous_iff_continuousAt.mpr
    (fun X => (low_frequency_amplitude_reference_derivative ell s X).continuousAt)
  have hi : Continuous (fun Z => ((lowFrequencyAmplitudeReference ell s Z)^2)⁻¹) :=
    (hm.pow 2).inv₀ (fun Z => pow_ne_zero _ (low_frequency_amplitude_reference_ne_zero ell hs Z))
  exact continuous_primitive (fun a b => hi.intervalIntegrable a b) 0

theorem low_frequency_amplitude_kernel_primitive (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (X Y : ℝ) :
    lowFrequencyAmplitudeKernel ell s X Y = (lowFrequencyAmplitudeReference ell s Y)^2*
      (lowFrequencyAmplitudePrimitive ell s (max X Y)-lowFrequencyAmplitudePrimitive ell s X) := by
  have hm : Continuous (lowFrequencyAmplitudeReference ell s) := continuous_iff_continuousAt.mpr
    (fun Z => (low_frequency_amplitude_reference_derivative ell s Z).continuousAt)
  have hi : Continuous (fun Z => ((lowFrequencyAmplitudeReference ell s Z)^2)⁻¹) :=
    (hm.pow 2).inv₀ (fun Z => pow_ne_zero _ (low_frequency_amplitude_reference_ne_zero ell hs Z))
  unfold lowFrequencyAmplitudePrimitive lowFrequencyAmplitudeKernel
  rw [intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable 0 (max X Y)) (hi.intervalIntegrable 0 X),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro Z hZ
  dsimp only
  rw [div_pow,div_eq_mul_inv]

theorem low_frequency_amplitude_kernel_row_continuous (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) : Continuous (lowFrequencyAmplitudeKernel ell s X) := by
  have hm : Continuous (lowFrequencyAmplitudeReference ell s) := continuous_iff_continuousAt.mpr
    (fun Z => (low_frequency_amplitude_reference_derivative ell s Z).continuousAt)
  have hp := low_frequency_amplitude_primitive_continuous ell hs
  have he : lowFrequencyAmplitudeKernel ell s X = fun Y => (lowFrequencyAmplitudeReference ell s Y)^2*
      (lowFrequencyAmplitudePrimitive ell s (max X Y)-lowFrequencyAmplitudePrimitive ell s X) :=
    funext (low_frequency_amplitude_kernel_primitive ell hs X)
  rw [he]
  exact (hm.pow 2).mul ((hp.comp (continuous_const.max continuous_id)).sub continuous_const)

theorem low_frequency_amplitude_kernel_column_continuous (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (Y : ℝ) : Continuous (fun X => lowFrequencyAmplitudeKernel ell s X Y) := by
  have hp := low_frequency_amplitude_primitive_continuous ell hs
  have he : (fun X => lowFrequencyAmplitudeKernel ell s X Y) = fun X => (lowFrequencyAmplitudeReference ell s Y)^2*
      (lowFrequencyAmplitudePrimitive ell s (max X Y)-lowFrequencyAmplitudePrimitive ell s X) :=
    funext (fun X => low_frequency_amplitude_kernel_primitive ell hs X Y)
  rw [he]
  exact continuous_const.mul ((hp.comp (continuous_id.max continuous_const)).sub hp)

noncomputable def lowFrequencyAmplitudeWeight (ell : ℕ) (u : ℝ) : ℂ :=
  (((8*lowFrequencyAmplitudeResidualConstant ell)*max (-u) 0*
    (exteriorRho (-u)-1)/exteriorRho (-u)^4:ℝ):ℂ)

theorem low_frequency_amplitude_weight_continuous (ell : ℕ) : Continuous (lowFrequencyAmplitudeWeight ell) := by
  have hr (u : ℝ) : exteriorRho (-u)^4 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one (-u))))
  unfold lowFrequencyAmplitudeWeight
  apply Complex.continuous_ofReal.comp
  exact (((continuous_const.mul (continuous_neg.max continuous_const)).mul
    ((exterior_rho_continuous.comp continuous_neg).sub continuous_const)).div
      ((exterior_rho_continuous.comp continuous_neg).pow 4) hr)

theorem low_frequency_amplitude_weight_integrable (ell : ℕ) : Integrable (lowFrequencyAmplitudeWeight ell) := by
  let f := fun Y : ℝ => (8*lowFrequencyAmplitudeResidualConstant ell)*max Y 0*(exteriorRho Y-1)/exteriorRho Y^4
  have hi : IntegrableOn f (Ioi 0) :=
    (low_frequency_amplitude_comparison_majorant_integrable ell (a:=0) le_rfl).congr_fun
      (fun Y hY => by dsimp [f]; rw [max_eq_left hY.le]) measurableSet_Ioi
  have hf : Integrable f := hi.integrable_of_forall_not_mem_eq_zero (fun Y hY => by
    dsimp [f]; rw [max_eq_right (le_of_not_gt hY)]; ring)
  have hc := Complex.ofRealCLM.integrable_comp hf
  have hn := (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp hc.aestronglyMeasurable |>.2 hc
  exact hn

noncomputable def lowFrequencyAmplitudeInteraction (ell : ℕ) (s : ℂ) (X u : ℝ) : ℂ :=
  -lowFrequencyAmplitudeKernel ell s (max (-X) 0) (-u)*lowFrequencyAmplitudePerturbation ell s (-u)

/-- All frequency dependence is in the actual reference and physical RW
perturbation; the L1 majorant is independent of s throughout the cone. -/
noncomputable def lowFrequencyAmplitudeOrderedPhysical (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeWeight ell) where
  kernel := lowFrequencyAmplitudeInteraction ell s
  row X := (((low_frequency_amplitude_kernel_row_continuous ell hs (max (-X) 0)).comp continuous_neg).neg).mul
    ((low_frequency_amplitude_perturbation_continuous ell hs).comp continuous_neg)
  column u := (((low_frequency_amplitude_kernel_column_continuous ell hs (-u)).comp
    (continuous_neg.max continuous_const)).neg).mul continuous_const
  support X u hXu := by
    unfold lowFrequencyAmplitudeInteraction
    rw [low_frequency_amplitude_kernel_zero ell s (show -u ≤ max (-X) 0 by
      exact (neg_le_neg hXu).trans (le_max_left _ _))]
    simp
  bound X u := by
    by_cases hu : -u ≤ max (-X) 0
    · unfold lowFrequencyAmplitudeInteraction
      rw [low_frequency_amplitude_kernel_zero ell s hu]
      simp
    · have hu' : max (-X) 0 ≤ -u := (le_of_not_ge hu)
      have h := low_frequency_amplitude_comparison_kernel_bound ell hs (le_max_right (-X) 0) hu'
      have hy : 0 ≤ -u := (le_max_right (-X) 0).trans hu'
      have hB : 0 ≤ 8*lowFrequencyAmplitudeResidualConstant ell := by
        dsimp [lowFrequencyAmplitudeResidualConstant]; positivity
      have hr := exterior_rho_gt_one (-u)
      have hpos : 0 ≤ (8*lowFrequencyAmplitudeResidualConstant ell)*(-u)*(exteriorRho (-u)-1)/exteriorRho (-u)^4 :=
        div_nonneg (mul_nonneg (mul_nonneg hB hy) (by linarith)) (pow_nonneg (by linarith) _)
      simpa only [lowFrequencyAmplitudeInteraction,lowFrequencyAmplitudeWeight,neg_mul,norm_neg,
        Complex.norm_real,Real.norm_eq_abs,max_eq_left hy,
        abs_of_nonneg hpos] using h

end RWZ
