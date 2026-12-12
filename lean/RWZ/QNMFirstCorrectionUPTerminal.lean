import RWZ.QNMFirstCorrectionUPCoordinates

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric ExteriorMatchingEndpoint
open scoped Topology

noncomputable def correctedUPSeed (ell : ℕ) (R : ℝ) : RadialState :=
  ((2*I,-1):RadialState)+((1/(sqrt R:ℂ)) • firstMatrix ell) ((2*I,-1):RadialState)

theorem corrected_UP_seed_bound (ell : ℕ) {R : ℝ} (hR : 1≤R) :
    ‖correctedUPSeed ell R‖≤2*(1+‖firstMatrix ell‖) := by
  have hv : ‖((2*I,-1):RadialState)‖=2 := by simp [Prod.norm_def,norm_mul]
  have he : correctedUPSeed ell R=
      (ContinuousLinearMap.id ℂ RadialState+(1/(sqrt R:ℂ)) • firstMatrix ell) ((2*I,-1):RadialState) := by
    rfl
  rw [he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (first_operator_bound (firstMatrix ell) hR) (norm_nonneg _)).trans_eq
      (by rw [hv];ring))

theorem corrected_UP_end_exact (ell : ℕ) (R : ℝ) (z : ℂ) :
    horizonCriticalTransferLeadingFrame false z (correctedUPSeed ell R)=
      (Complex.exp (-z)+(2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))*Complex.exp z,
       -Complex.exp (-z)+(2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))*Complex.exp z) := by
  simp only [correctedUPSeed,ContinuousLinearMap.smul_apply,first_matrix_seed_exact,
    horizonCriticalTransferLeadingFrame,ContinuousLinearMap.comp_apply,
    horizon_critical_transfer_connection_end,horizonCriticalTransferPlane,
    horizon_critical_transfer_matrix_apply,Prod.smul_mk,smul_eq_mul,Prod.fst_add,Prod.snd_add,
    Prod.fst,Prod.snd]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp [I_sq] <;> ring

/-- Literal actual UP terminal state, BOTH rows and the explicit first
coefficient, on the same whole-disk analytic family. Physical-bank
identification remains guarded by physical_state_bank_dictionary. -/
theorem actual_UP_terminal_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 8*(a+1)*δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      let z := affineBesselPoint s R (δ*R)
      ‖transferState ell a R farHeight s (δ*R)-
        (Complex.exp (-z)+(2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))*Complex.exp z,
         -Complex.exp (-z)+(2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))*Complex.exp z)‖≤C/R := by
  obtain ⟨δ,Rq,Cq,hδ,hδ1,hδa,hRq,hCq,hq⟩ := actual_UP_coordinates_first ell hell ha
  let K := horizonCriticalTransferEndpointConstant
  let M := 2*(1+‖firstMatrix ell‖)
  let C := 2*besselAffineFrameBound*Cq+(2*K/δ)*M
  have hK : 0≤K := horizon_critical_transfer_endpoint_constant_nonneg
  have hBF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
  refine ⟨δ,max Rq (max (besselAffineFrameDiskCutoff a) (4/δ)),C,hδ,hδ1,hδa,
    hRq.trans_le (le_max_left _ _),by dsimp [C,M];positivity,?_⟩
  intro R hR s hs
  dsimp only
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRd : 4/δ≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := hRq.trans_le hRqR
  have hR1 : 1≤R := (bessel_affine_frame_cutoff_scalar ha.le hRg).1
  have hT : 4≤δ*R := by have hh := (div_le_iff₀ hδ).mp hRd;nlinarith only [hh]
  let z := affineBesselPoint s R (δ*R)
  let v := actualCoordinates ell a R farHeight s (δ*R)
  let w := correctedUPSeed ell R
  let F := besselFramePerturbationFrame z
  let G := horizonCriticalTransferLeadingFrame false z
  have hstrip : BesselAffineFrameStrip z := by
    have hh := long_path_strip ha.le hRg hs hδ.le hδa (δ*R)
      (show δ*R∈window δ R from ⟨by nlinarith only [hδ,hRp],le_rfl⟩)
    simpa only [←bessel_affine_frame_disk_point_affine,affineBesselPoint,besselAffineFrameDiskPoint,z] using hh
  have hstate : transferState ell a R farHeight s (δ*R)=F v := by
    exact (bessel_frame_perturbation_inverse_right (bessel_affine_frame_strip_reflected_slit hstrip) _).symm
  have hv : ‖v-w‖≤Cq/R := by
    have hh:=hq R hRqR s hs
    simpa only [v,w,correctedUPSeed,sub_add_eq_sub_sub] using hh
  have hw : ‖w‖≤M := corrected_UP_seed_bound ell hR1
  have hF : ‖F‖≤2*besselAffineFrameBound := (bessel_affine_frame_operator_bounds hstrip).1
  have hFG : ‖F-G‖≤(2*K/δ)/R := by
    have hh := long_endpoint_frame_error false ha.le hRg hs hδ.le hδa hT
    simpa only [longEndpoint,Bool.false_eq_true,if_false,affineBesselPoint,besselAffineFrameDiskPoint,z,F,G]
      using hh.trans_eq (by ring)
  have h1 := (F.le_opNorm (v-w)).trans (mul_le_mul hF hv (norm_nonneg _) (by positivity))
  have h2 := ((F-G).le_opNorm w).trans (mul_le_mul hFG hw (norm_nonneg _) (by positivity))
  have hid : F v-G w=F (v-w)+(F-G) w := by simp only [map_sub,ContinuousLinearMap.sub_apply];abel
  rw [←corrected_UP_end_exact ell R z,hstate]
  change ‖F v-G w‖≤C/R
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C];ring))

end RWZ.QNMFirstCorrection
