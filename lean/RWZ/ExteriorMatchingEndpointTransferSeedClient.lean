import RWZ.ExteriorMatchingEndpointTransferClient
import RWZ.BesselAffineFramePerturbationEndpoints

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def outgoingPlaneState (z : ℂ) : RadialState :=
  (Complex.exp (-z),-Complex.exp (-z))
noncomputable def physicalInitialCoordinates (ell : ℕ) (a R B : ℝ) (s : ℂ) : RadialState :=
  besselFramePerturbationInverse (affineBesselPoint s R (-Real.sqrt R))
    (transferState ell a R B s (-Real.sqrt R))

theorem scaled_unit_pair_error (φ : ℂ) (v : RadialState) {ε : ℝ}
    (hv : ‖v.1-1‖ ≤ ε ∧ ‖v.2-1‖ ≤ ε) :
    ‖(φ*v.1,-φ*v.2)-(φ,-φ)‖ ≤ ‖φ‖*ε := by
  change max ‖φ*v.1-φ‖ ‖-φ*v.2-(-φ)‖ ≤ ‖φ‖*ε
  apply max_le
  · rw [show φ*v.1-φ = φ*(v.1-1) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_left hv.1 (norm_nonneg φ)
  · rw [show -φ*v.2-(-φ) = -φ*(v.2-1) by ring,norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg φ)

/-- Actual physical endpoint versus its outgoing plane, in absolute
both-row state norm, on the whole disk. The seed is derived, not an
entry-germ assumption. -/
theorem actual_initial_plane_error (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      R0 ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖transferState ell a R B s (-Real.sqrt R)-outgoingPlaneState (affineBesselPoint s R (-Real.sqrt R))‖ ≤ C/Real.sqrt R := by
  obtain ⟨R0,C,hR0,hC,hseed⟩ := actual_endpoint_sqrt_error ell hell ha hB
  refine ⟨max R0 (besselAffineFrameDiskCutoff a),Real.exp 2*C,
    lt_of_lt_of_le hR0 (le_max_left _ _),by positivity,?_⟩
  intro R s hR hs
  have hRseed := (le_max_left _ _).trans hR
  have hRframe := (le_max_right _ _).trans hR
  have hRp := (bessel_affine_frame_cutoff_two_radius ha.le hRframe).1
  have hz := bessel_affine_frame_disk_strip ha.le hRframe hs (bessel_affine_frame_endpoint_time true R)
  change BesselAffineFrameStrip (affineBesselPoint s R (-Real.sqrt R)) at hz
  have he : ‖Complex.exp (-affineBesselPoint s R (-Real.sqrt R))‖ ≤ Real.exp 2 := by
    rw [Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith [hz.1])
  rw [transfer_initial_endpoint ell a B hRp s]
  exact (scaled_unit_pair_error _ _ (hseed R s hRseed hs)).trans
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C/Real.sqrt R)).trans_eq (by ring))

/-- Actual I/K both-row endpoint error for the candidate model vector.
This imports the proved unit phases, not just the frame Wronskian. -/
theorem actual_model_initial_error {a R : ℝ} {s : ℂ} (ha : 0 ≤ a)
    (hR : besselAffineFrameDiskCutoff a ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖besselFramePerturbationFrame (affineBesselPoint s R (-Real.sqrt R)) (2*Complex.I,-1)-
        outgoingPlaneState (affineBesselPoint s R (-Real.sqrt R))‖ ≤
      (486*Real.exp 2*‖besselSecondUnitConstant⁻¹‖)/Real.sqrt R := by
  have h0 := bessel_affine_frame_disk_endpoint_plane false true ha hR hs
  have h1 := bessel_affine_frame_disk_endpoint_plane true true ha hR hs
  simp only [besselAffineFrameEndpointTime,Bool.false_eq_true,if_true,if_false,add_zero,
    besselFramePerturbationRow] at h0 h1
  rw [bessel_frame_perturbation_frame_apply]
  change max
    ‖besselFramePerturbationColumn false (affineBesselPoint s R (-Real.sqrt R))*(2*Complex.I)+
      besselFramePerturbationColumn true (affineBesselPoint s R (-Real.sqrt R))*(-1)-Complex.exp (-affineBesselPoint s R (-Real.sqrt R))‖
    ‖besselFramePerturbationFirst false (affineBesselPoint s R (-Real.sqrt R))*(2*Complex.I)+
      besselFramePerturbationFirst true (affineBesselPoint s R (-Real.sqrt R))*(-1)-(-Complex.exp (-affineBesselPoint s R (-Real.sqrt R)))‖ ≤ _
  apply max_le
  · convert h0 using 1
    congr 1
    simp only [affineBesselPoint,besselAffineFrameDiskPoint]
    ring
  · convert h1 using 1
    congr 1
    simp only [affineBesselPoint,besselAffineFrameDiskPoint]
    ring

/-- ACTUAL physical initial lifted-frame coordinates, uniformly through
the whole disk. The coefficients(2i,-1) follow from the actual endpoint
state AND actual I/K unit estimates. They are never a caller premise. -/
theorem physical_initial_coordinates_error (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      R0 ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖physicalInitialCoordinates ell a R B s-(2*Complex.I,-1)‖ ≤ C/Real.sqrt R := by
  obtain ⟨R0,C0,hR0,hC0,hphysical⟩ := actual_initial_plane_error ell hell ha hB
  let CK := 486*Real.exp 2*‖besselSecondUnitConstant⁻¹‖
  let C := besselAffineFrameBound*(C0+CK)
  have hBf : 0 < besselAffineFrameBound := lt_of_lt_of_le zero_lt_one bessel_affine_frame_bound_spec.1
  have hCK : 0 ≤ CK := by dsimp [CK]; positivity
  refine ⟨max R0 (besselAffineFrameDiskCutoff a),C,
    lt_of_lt_of_le hR0 (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R s hR hs
  have hRseed := (le_max_left _ _).trans hR
  have hRframe := (le_max_right _ _).trans hR
  let z := affineBesselPoint s R (-Real.sqrt R)
  let ψ := transferState ell a R B s (-Real.sqrt R)
  have hz : BesselAffineFrameStrip z := bessel_affine_frame_disk_strip ha.le hRframe hs
    (bessel_affine_frame_endpoint_time true R)
  have hslit := bessel_affine_frame_strip_reflected_slit hz
  have hi := (bessel_affine_frame_operator_bounds hz).2
  have hphy := hphysical R s hRseed hs
  have hmodel := actual_model_initial_error ha.le hRframe hs
  have hd : ‖ψ-besselFramePerturbationFrame z (2*Complex.I,-1)‖ ≤ (C0+CK)/Real.sqrt R := by
    rw [show ψ-besselFramePerturbationFrame z (2*Complex.I,-1) =
      (ψ-outgoingPlaneState z)-(besselFramePerturbationFrame z (2*Complex.I,-1)-outgoingPlaneState z) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hphy hmodel).trans_eq (by dsimp [CK]; ring))
  have he : physicalInitialCoordinates ell a R B s-(2*Complex.I,-1) =
      besselFramePerturbationInverse z (ψ-besselFramePerturbationFrame z (2*Complex.I,-1)) := by
    rw [map_sub,bessel_frame_perturbation_inverse_left hslit]
    rfl
  rw [he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul hi hd (norm_nonneg _) hBf.le).trans_eq (by dsimp [C]; ring))

end RWZ.ExteriorMatchingEndpoint
