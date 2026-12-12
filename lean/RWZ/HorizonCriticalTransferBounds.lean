import RWZ.HorizonCriticalTransferIdentity
import RWZ.HorizonCriticalTransferPlanes
import RWZ.BesselAffineFramePerturbationEndpoints
import RWZ.CriticalCollarBesselConsumer

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonCriticalTransferEndpointConstant : ℝ :=
  162*Real.exp 2*‖besselSecondUnitConstant⁻¹‖

noncomputable def horizonCriticalTransferBesselOperator (s : ℂ) (R : ℝ) :=
  horizonCriticalTransferJ.comp ((besselFramePerturbationFrame (horizonCriticalScaled s R (sqrt R))).comp
    ((besselFramePerturbationInverse (horizonCriticalScaled s R (-sqrt R))).comp horizonCriticalTransferJ))

theorem horizon_critical_transfer_endpoint_constant_nonneg :
    0≤horizonCriticalTransferEndpointConstant := by unfold horizonCriticalTransferEndpointConstant; positivity

theorem horizon_critical_transfer_plane_bounds {z : ℂ} (hz : |z.re|≤2) :
    ‖horizonCriticalTransferPlane z‖≤2*Real.exp 2 ∧
    ‖horizonCriticalTransferPlaneInverse z‖≤Real.exp 2 := by
  have he : ‖Complex.exp z‖≤Real.exp 2 := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans hz)
  have hn : ‖Complex.exp (-z)‖≤Real.exp 2 := by
    rw [Complex.norm_exp,Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith [abs_le.mp hz])
  constructor
  · apply horizon_critical_transfer_matrix_norm _ _ _ _ _ (by positivity)
    · linarith
    · simp only [norm_neg]; linarith
  · apply horizon_critical_transfer_matrix_norm _ _ _ _ _ (by positivity)
    · simp only [norm_div,norm_neg,Complex.norm_ofNat]; linarith
    · simp only [norm_div,Complex.norm_ofNat]; linarith

theorem horizon_critical_transfer_wave_map_norm : ‖horizonCriticalTransferWaveMap‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [horizon_critical_transfer_wave_map,Prod.norm_def]
  apply max_le
  · linarith [norm_fst_le v,norm_nonneg v]
  · have hh := norm_add_le (2*Complex.I*v.1) v.2
    simp only [norm_mul,Complex.norm_ofNat,norm_I,mul_one] at hh
    linarith [norm_fst_le v,norm_snd_le v]

theorem horizon_critical_transfer_leading_norm {a R : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ‖horizonCriticalTransferLeadingOperator s R‖≤6*(Real.exp 2)^2 := by
  have hstart := horizon_critical_collar_affine_strip ha hR hs
    (show |-sqrt R|≤sqrt R by simp [abs_of_nonneg (sqrt_nonneg R)])
  have hend := horizon_critical_collar_affine_strip ha hR hs
    (show |sqrt R|≤sqrt R by simp [abs_of_nonneg (sqrt_nonneg R)])
  have hps := (horizon_critical_transfer_plane_bounds (z:=horizonCriticalScaled s R (-sqrt R))
    (abs_le.mpr ⟨by linarith [hstart.1],by linarith [hstart.2]⟩)).2
  have hpe := (horizon_critical_transfer_plane_bounds (z:=horizonCriticalScaled s R (sqrt R))
    (abs_le.mpr ⟨by linarith [hend.1],by linarith [hend.2]⟩)).1
  have hJ := horizon_critical_transfer_J_opnorm
  unfold horizonCriticalTransferLeadingOperator
  calc
    _ ≤ ‖horizonCriticalTransferJ‖*(‖horizonCriticalTransferPlane (horizonCriticalScaled s R (sqrt R))‖*
      (‖horizonCriticalTransferWaveMap‖*(‖horizonCriticalTransferPlaneInverse (horizonCriticalScaled s R (-sqrt R))‖*
        ‖horizonCriticalTransferJ‖))) := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ 1*((2*Real.exp 2)*(3*((Real.exp 2)*1))) := by gcongr; exact horizon_critical_transfer_wave_map_norm
    _ = _ := by ring

/-- All four actual unit endpoint errors imply an operator error in the
max norm, with no selected-column or derivative-row omission. -/
theorem horizon_critical_transfer_endpoint_error (start : Bool) {a R : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    let z := horizonCriticalScaled s R (besselAffineFrameEndpointTime start R)
    ‖besselFramePerturbationFrame z-horizonCriticalTransferLeadingFrame start z‖≤
      2*horizonCriticalTransferEndpointConstant/sqrt R := by
  dsimp only
  let z := horizonCriticalScaled s R (besselAffineFrameEndpointTime start R)
  have hh (first b : Bool) : ‖besselFramePerturbationRow first b z-besselAffineFrameLeading first start b z‖≤
      horizonCriticalTransferEndpointConstant/sqrt R := by
    simpa only [z,horizon_critical_collar_affine,horizonCriticalTransferEndpointConstant] using
      bessel_affine_frame_disk_endpoint_units first start b ha hR hs
  have he : besselFramePerturbationFrame z-horizonCriticalTransferLeadingFrame start z=
      horizonCriticalTransferMatrix
        (besselFramePerturbationRow false false z-besselAffineFrameLeading false start false z)
        (besselFramePerturbationRow false true z-besselAffineFrameLeading false start true z)
        (besselFramePerturbationRow true false z-besselAffineFrameLeading true start false z)
        (besselFramePerturbationRow true true z-besselAffineFrameLeading true start true z) := by
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;> simp only [ContinuousLinearMap.sub_apply,bessel_frame_perturbation_frame_apply,
      horizon_critical_transfer_leading_frame_apply,horizon_critical_transfer_matrix_apply,
      besselFramePerturbationRow,if_true,Bool.false_eq_true,if_false] <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [he]
  apply horizon_critical_transfer_matrix_norm _ _ _ _ _ (by
    have hc:=horizon_critical_transfer_endpoint_constant_nonneg; positivity)
  · convert add_le_add (hh false false) (hh false true) using 1 <;> ring
  · convert add_le_add (hh true false) (hh true true) using 1 <;> ring

/-- Scalar q-error conversion only: the actual LEFT q has already been
supplied by HorizonCriticalCollar; no right-branch potential is identified. -/
theorem horizon_critical_transfer_actual_bessel_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ‖horizonCriticalInnerOperator ell R s-horizonCriticalTransferBesselOperator s R‖≤
        (besselAffineFrameBound*criticalCollarBesselErrorConstant ell)/sqrt R := by
  obtain ⟨Rq,hRq,hq⟩ := horizon_critical_collar_affine_error ha
  refine ⟨max Rq (besselAffineFrameDiskCutoff a),lt_of_lt_of_le hRq (le_max_left _ _),?_⟩
  intro R hR s hs
  have hRg := (le_max_right _ _).trans hR
  have ht : sqrt R∈Icc (-sqrt R) (sqrt R) := ⟨by linarith [sqrt_nonneg R],le_rfl⟩
  have hY := (hq R ((le_max_left _ _).trans hR) ell s hs _ ht).trans
    (critical_collar_bessel_exponential_rate ell ((bessel_affine_frame_cutoff_scalar ha hRg).1))
  have hi := (bessel_affine_frame_operator_bounds
    (horizon_critical_collar_affine_strip (t := -sqrt R) ha hRg hs (by simp [abs_of_nonneg (sqrt_nonneg R)]))).2
  rw [horizon_critical_transfer_inner_eq ell hell ha hRg hs]
  have he : horizonCriticalTransferFramed ell R s (sqrt R)-horizonCriticalTransferBesselOperator s R =
    horizonCriticalTransferJ.comp
      ((besselAffineFrameDiskPropagator s R (horizonCriticalCoefficient ell s R) (sqrt R)-
        besselFramePerturbationFrame (horizonCriticalScaled s R (sqrt R))).comp
        ((besselFramePerturbationInverse (horizonCriticalScaled s R (-sqrt R))).comp horizonCriticalTransferJ)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [horizonCriticalTransferFramed,horizonCriticalTransferBesselOperator,map_sub]
  rw [he]
  have hJ := horizon_critical_transfer_J_opnorm
  have hC := (critical_collar_bessel_error_constant_pos ell).le
  have hB : 0≤besselAffineFrameBound := (norm_nonneg _).trans hi
  calc
    _ ≤ ‖horizonCriticalTransferJ‖*(‖besselAffineFrameDiskPropagator s R (horizonCriticalCoefficient ell s R) (sqrt R)-
        besselFramePerturbationFrame (horizonCriticalScaled s R (sqrt R))‖*
      (‖besselFramePerturbationInverse (horizonCriticalScaled s R (-sqrt R))‖*‖horizonCriticalTransferJ‖)) := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ 1*((criticalCollarBesselErrorConstant ell/sqrt R)*(besselAffineFrameBound*1)) := by gcongr
    _ = _ := by ring

end RWZ
