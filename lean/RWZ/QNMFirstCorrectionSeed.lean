import RWZ.QNMFirstCorrectionOuter
import RWZ.QNMFirstCorrectionLongUnits
import RWZ.ExteriorMatchingEndpointTransferSeedClient

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory ExteriorMatchingEndpoint
open scoped Topology

noncomputable def gapPhase (R B δ : ℝ) (s : ℂ) : ℂ :=
  initialPhase R B s*Complex.exp (ExteriorCollar.descentK s 1*((B-π-δ:ℝ):ℂ))
noncomputable def gapUnits (ell : ℕ) (a R B δ : ℝ) (s : ℂ) : RadialState :=
  ((actualState ell a R B s (B-π-δ)).1/gapPhase R B δ s,
   (actualState ell a R B s (B-π-δ)).2/gapPhase R B δ s)

theorem gap_phase_nonzero (R B δ : ℝ) (s : ℂ) : gapPhase R B δ s≠0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem start_transfer_time {R : ℝ} (hR : 0<R) (B δ : ℝ) :
    transferTime R B (-δ*R)=B-π-δ := by unfold transferTime;field_simp;ring

theorem start_transfer_phase {R : ℝ} (hR : 0<R) (B δ : ℝ) (s : ℂ) :
    Complex.exp (s*(I*(π:ℂ)))*gapPhase R B δ s=
      Complex.exp (-affineBesselPoint s R (-δ*R)) := by
  have he := exact_descent_phase (1/R) B s (transferTime R B (-δ*R))
  rw [fixed_collar_descent_point hR.ne',start_transfer_time hR] at he
  change gapPhase R B δ s=Complex.exp (-s*fixedCollarPoint R (-δ*R)) at he
  rw [he,←Complex.exp_add]
  congr 1
  rw [←affine_bessel_coordinate hR.ne']
  ring

theorem start_transfer_units (ell : ℕ) (a B δ : ℝ) {R : ℝ} (hR : 0<R) (s : ℂ) :
    transferState ell a R B s (-δ*R)=
      (Complex.exp (-affineBesselPoint s R (-δ*R))*(gapUnits ell a R B δ s).1,
       -Complex.exp (-affineBesselPoint s R (-δ*R))*(gapUnits ell a R B δ s).2) := by
  rw [←start_transfer_phase hR B δ s]
  simp only [transferState,start_transfer_time hR,gapUnits,Prod.fst,Prod.snd]
  apply Prod.ext <;> dsimp only <;> field_simp [gap_phase_nonzero R B δ s] <;> ring

theorem leading_start_seed (z : ℂ) :
    horizonCriticalTransferLeadingFrame true z (2*I,-1)=outgoingPlaneState z := by
  have hc : horizonCriticalTransferConnection true (2*I,-1)=(1,0) := by
    rw [horizon_critical_transfer_connection_start]
    apply Prod.ext <;> norm_num <;> ring_nf <;> simp [I_sq] <;> norm_num
  simp only [horizonCriticalTransferLeadingFrame,ContinuousLinearMap.comp_apply,hc,
    horizonCriticalTransferPlane,horizon_critical_transfer_matrix_apply,outgoingPlaneState,
    Prod.fst,Prod.snd,mul_one,mul_zero,add_zero]

/-- Actual incoming lifted coordinates to O(1/R), with exact phase and
actual BOTH-row UP unit data. No horizon-IN sqrt correction is used. -/
theorem actual_seed_model_error (ell : ℕ) (hell : 2≤ell) {a δ : ℝ} (ha : 0<a)
    (hδ : 0<δ) (hδ1 : δ≤1) (hδa : 8*(a+1)*δ≤1) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖actualInitialCoordinates ell a R farHeight δ s-((2*I,-1):RadialState)‖≤C/R := by
  have hB : max ExteriorCollar.farHeight (π+2)<farHeight := by
    unfold farHeight
    exact lt_add_one _
  obtain ⟨Rq,Cq,hRq,hCq,hq⟩ := actual_fixed_gap_unit_error ell hell ha hδ hδ1 hB
  let K := horizonCriticalTransferEndpointConstant
  let C := besselAffineFrameBound*(Real.exp 2*Cq+4*K/δ)
  have hK : 0≤K := horizon_critical_transfer_endpoint_constant_nonneg
  have hBF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
  refine ⟨max Rq (max (besselAffineFrameDiskCutoff a) (4/δ)),C,
    hRq.trans_le (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro R hR s hs
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRd : 4/δ≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := hRq.trans_le hRqR
  have hT : 4≤δ*R := by have hh := (div_le_iff₀ hδ).mp hRd;nlinarith only [hh]
  let z := affineBesselPoint s R (-δ*R)
  let ψ := transferState ell a R farHeight s (-δ*R)
  let v : RadialState := (2*I,-1)
  have hstart : -δ*R∈window δ R := ⟨le_rfl,by nlinarith only [hδ,hRp]⟩
  have hstrip : BesselAffineFrameStrip z := by
    have hh := long_path_strip ha.le hRg hs hδ.le hδa (-δ*R) hstart
    simpa only [←bessel_affine_frame_disk_point_affine,affineBesselPoint,besselAffineFrameDiskPoint,z] using hh
  have hunit : ‖ψ-outgoingPlaneState z‖≤(Real.exp 2*Cq)/R := by
    have hrows := hq R s hRqR hs
    have hg : ‖(gapUnits ell a R farHeight δ s).1-1‖≤Cq/R ∧
        ‖(gapUnits ell a R farHeight δ s).2-1‖≤Cq/R := hrows
    have he : ‖Complex.exp (-z)‖≤Real.exp 2 := by
      rw [Complex.norm_exp,Complex.neg_re]
      exact Real.exp_le_exp.mpr (by linarith only [hstrip.1])
    change ‖transferState ell a R farHeight s (-δ*R)-outgoingPlaneState z‖≤_
    rw [start_transfer_units ell a farHeight δ hRp s]
    exact (scaled_unit_pair_error _ _ hg).trans
      ((mul_le_mul_of_nonneg_right he (div_nonneg hCq.le hRp.le)).trans_eq (by ring))
  have hframe : ‖besselFramePerturbationFrame z-horizonCriticalTransferLeadingFrame true z‖≤2*K/(δ*R) := by
    simpa only [longEndpoint,if_true,affineBesselPoint,besselAffineFrameDiskPoint,z] using
      long_endpoint_frame_error true ha.le hRg hs hδ.le hδa hT
  have hv : ‖v‖=2 := by simp [v,Prod.norm_def,norm_mul]
  have hmodel : ‖besselFramePerturbationFrame z v-outgoingPlaneState z‖≤(4*K/δ)/R := by
    rw [←leading_start_seed z]
    have he := ((besselFramePerturbationFrame z-horizonCriticalTransferLeadingFrame true z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hframe (norm_nonneg v))
    rw [hv] at he
    simpa only [ContinuousLinearMap.sub_apply] using he.trans_eq (by ring)
  have hd : ‖ψ-besselFramePerturbationFrame z v‖≤(Real.exp 2*Cq+4*K/δ)/R := by
    exact (norm_sub_le_norm_sub_add_norm_sub ψ (outgoingPlaneState z) _).trans
      ((add_le_add hunit (by simpa only [norm_sub_rev] using hmodel)).trans_eq (by ring))
  have hi : actualInitialCoordinates ell a R farHeight δ s-v=
      besselFramePerturbationInverse z (ψ-besselFramePerturbationFrame z v) := by
    rw [map_sub,bessel_frame_perturbation_inverse_left (bessel_affine_frame_strip_reflected_slit hstrip)]
    rfl
  rw [hi]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul (bessel_affine_frame_operator_bounds hstrip).2 hd (norm_nonneg _) hBF.le).trans_eq (by dsimp [C];ring))

end RWZ.QNMFirstCorrection
