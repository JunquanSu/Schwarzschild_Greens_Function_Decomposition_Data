import RWZ.HorizonCriticalTransferBounds

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonCriticalTransferLeadingErrorConstant : ℝ :=
  2*horizonCriticalTransferEndpointConstant*besselAffineFrameBound*(1+6*(Real.exp 2)^2)
noncomputable def horizonCriticalTransferErrorConstant (ell : ℕ) : ℝ :=
  besselAffineFrameBound*criticalCollarBesselErrorConstant ell+horizonCriticalTransferLeadingErrorConstant

theorem horizon_critical_transfer_leading_error_constant_nonneg :
    0≤horizonCriticalTransferLeadingErrorConstant := by
  have hK := horizon_critical_transfer_endpoint_constant_nonneg
  have hB := bessel_affine_frame_bound_spec.1
  unfold horizonCriticalTransferLeadingErrorConstant
  positivity

theorem horizon_critical_transfer_error_constant_pos (ell : ℕ) :
    0<horizonCriticalTransferErrorConstant ell := by
  have hB : 0<besselAffineFrameBound := lt_of_lt_of_le zero_lt_one bessel_affine_frame_bound_spec.1
  have hC := critical_collar_bessel_error_constant_pos ell
  have hL := horizon_critical_transfer_leading_error_constant_nonneg
  unfold horizonCriticalTransferErrorConstant
  positivity

/-- Actual Bessel transition versus the explicitly derived leading two-wave
operator. Both initial columns and both output rows use the endpoint error. -/
theorem horizon_critical_transfer_bessel_leading_error {a R : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ‖horizonCriticalTransferBesselOperator s R-horizonCriticalTransferLeadingOperator s R‖≤
      horizonCriticalTransferLeadingErrorConstant/sqrt R := by
  let zs := horizonCriticalScaled s R (-sqrt R)
  let ze := horizonCriticalScaled s R (sqrt R)
  let F := besselFramePerturbationFrame
  let G := horizonCriticalTransferLeadingFrame
  let L := horizonCriticalTransferLeadingOperator s R
  let B := besselAffineFrameBound
  let E := 2*horizonCriticalTransferEndpointConstant/sqrt R
  let M := 6*(Real.exp 2)^2
  have hstrip := horizon_critical_collar_affine_strip (t := -sqrt R) ha hR hs
    (by simp [abs_of_nonneg (sqrt_nonneg R)])
  have hi : ‖besselFramePerturbationInverse zs‖≤B := (bessel_affine_frame_operator_bounds hstrip).2
  have hsE : ‖G true zs-F zs‖≤E := by
    rw [norm_sub_rev]
    simpa only [besselAffineFrameEndpointTime,if_true] using horizon_critical_transfer_endpoint_error true ha hR hs
  have heE : ‖F ze-G false ze‖≤E := by
    simpa only [besselAffineFrameEndpointTime,Bool.false_eq_true,if_false] using horizon_critical_transfer_endpoint_error false ha hR hs
  have hL : ‖L‖≤M := horizon_critical_transfer_leading_norm ha hR hs
  have hB : 0≤B := (norm_nonneg _).trans hi
  have hE : 0≤E := (norm_nonneg _).trans heE
  have hM : 0≤M := by dsimp [M]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have hc:=horizon_critical_transfer_leading_error_constant_nonneg; positivity)
  intro v
  let w := besselFramePerturbationInverse zs (horizonCriticalTransferJ v)
  have hw : ‖w‖≤B*‖v‖ := by
    calc
      _ ≤ ‖besselFramePerturbationInverse zs‖*‖horizonCriticalTransferJ v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B*‖v‖ := by rw [horizon_critical_transfer_J_norm]; gcongr
  have hid : horizonCriticalTransferJ (F zs w)=v := by
    rw [bessel_frame_perturbation_inverse_right (bessel_affine_frame_strip_reflected_slit hstrip),
      horizon_critical_transfer_J_twice]
  have hint : L (horizonCriticalTransferJ (G true zs w))=horizonCriticalTransferJ (G false ze w) :=
    horizon_critical_transfer_leading_intertwine s R w
  have heq : (horizonCriticalTransferBesselOperator s R-L) v=
      horizonCriticalTransferJ ((F ze-G false ze) w)+L (horizonCriticalTransferJ ((G true zs-F zs) w)) := by
    have hh : horizonCriticalTransferBesselOperator s R v=horizonCriticalTransferJ (F ze w) := rfl
    simp only [ContinuousLinearMap.sub_apply,map_sub,map_add]
    rw [hh, hint, hid]
    abel
  have hn1 : ‖(F ze-G false ze) w‖≤E*(B*‖v‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul heE hw (norm_nonneg _) hE)
  have hn2 : ‖(G true zs-F zs) w‖≤E*(B*‖v‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hsE hw (norm_nonneg _) hE)
  rw [heq]
  calc
    _ ≤ ‖horizonCriticalTransferJ ((F ze-G false ze) w)‖+
      ‖L (horizonCriticalTransferJ ((G true zs-F zs) w))‖ := norm_add_le _ _
    _ ≤ E*(B*‖v‖)+M*(E*(B*‖v‖)) := by
      apply add_le_add
      · simpa only [horizon_critical_transfer_J_norm] using hn1
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hL (by simpa only [horizon_critical_transfer_J_norm] using hn2) (norm_nonneg _) hM)
    _ = (horizonCriticalTransferLeadingErrorConstant/sqrt R)*‖v‖ := by
      dsimp [E,M,B,horizonCriticalTransferLeadingErrorConstant]; ring

/-- Actual LEFT inner transition on the WHOLE closed frequency disk.
The actual potential, initial propagator and two-row endpoint units are all
internal. In particular no horizon nonresonance or H-entry premise occurs. -/
theorem horizon_critical_transfer_actual_leading_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ‖horizonCriticalInnerOperator ell R s-horizonCriticalTransferLeadingOperator s R‖≤
        horizonCriticalTransferErrorConstant ell/sqrt R := by
  obtain ⟨Rb,hRb,hb⟩ := horizon_critical_transfer_actual_bessel_error ell hell ha
  refine ⟨max Rb (besselAffineFrameDiskCutoff a),lt_of_lt_of_le hRb (le_max_left _ _),?_⟩
  intro R hR s hs
  have hRg := (le_max_right _ _).trans hR
  have h1 := hb R ((le_max_left _ _).trans hR) s hs
  have h2 := horizon_critical_transfer_bessel_leading_error ha hRg hs
  calc
    _ ≤ ‖horizonCriticalInnerOperator ell R s-horizonCriticalTransferBesselOperator s R‖+
      ‖horizonCriticalTransferBesselOperator s R-horizonCriticalTransferLeadingOperator s R‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (besselAffineFrameBound*criticalCollarBesselErrorConstant ell)/sqrt R+
      horizonCriticalTransferLeadingErrorConstant/sqrt R := add_le_add h1 h2
    _ = _ := by unfold horizonCriticalTransferErrorConstant; ring

/-- The operator estimate controls arbitrary input vectors and hence BOTH
columns and BOTH state rows in the actual period normalization. -/
theorem horizon_critical_transfer_actual_action_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a → ∀ v : RadialState,
      ‖horizonCriticalInnerOperator ell R s v-horizonCriticalTransferLeadingOperator s R v‖≤
        (C/sqrt R)*‖v‖ := by
  obtain ⟨R0,hR0,hb⟩ := horizon_critical_transfer_actual_leading_error ell hell ha
  refine ⟨R0,horizonCriticalTransferErrorConstant ell,hR0,horizon_critical_transfer_error_constant_pos ell,?_⟩
  intro R hR s hs v
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hb R hR s hs) (norm_nonneg v))

end RWZ
