import RWZ.QNMFirstCorrectionHorizonModel
import RWZ.QNMFirstCorrectionFramedError

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

/-- Internal finite endpoint assembly; the final theorem supplies the actual
ordered-operator error internally. -/
theorem horizon_inner_error_from_operator (ell : ℕ) (hell : 2≤ell)
    {a R δ Cq : ℝ} {s : ℂ} (ha : 0≤a)
    (hRg : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0<δ) (hδa : 8*(a+1)*δ≤1) (hT : 4≤δ*R) (hCq : 0<Cq)
    (hop : ‖longCoordinates s R δ (horizonCriticalCoefficient ell s R) (δ*R)-
      ContinuousLinearMap.id ℂ RadialState-(1/(sqrt R:ℂ)) • horizonFirstMatrix ell‖≤Cq/R) :
    ‖horizonLongInner ell R δ s-horizonLongModel ell R δ s‖≤
      ((2*besselAffineFrameBound*Cq+(2*horizonCriticalTransferEndpointConstant/δ)*(1+‖horizonFirstMatrix ell‖)+
        (12*(Real.exp 2)^2*(1+‖horizonFirstMatrix ell‖))*(2*horizonCriticalTransferEndpointConstant/δ))*
        besselAffineFrameBound)/R := by
  let K := 2*horizonCriticalTransferEndpointConstant/δ
  let M := 1+‖horizonFirstMatrix ell‖
  let B := 12*(Real.exp 2)^2*M
  have hK : 0≤K := by have hh:=horizon_critical_transfer_endpoint_constant_nonneg;dsimp [K];positivity
  have hM : 0<M := by dsimp [M];positivity
  have hB : 0<B := by dsimp [B];positivity
  have hBF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
  have hR1 : 1≤R := (bessel_affine_frame_cutoff_scalar ha hRg).1
  have hRp : 0<R := zero_lt_one.trans_le hR1
  let zs := horizonCriticalScaled s R (-δ*R)
  let ze := horizonCriticalScaled s R (δ*R)
  have hstrip (b : Bool) : BesselAffineFrameStrip
      (horizonCriticalScaled s R (longEndpoint b δ R)) := by
    rw [horizon_critical_collar_affine,bessel_affine_frame_disk_point_affine]
    exact long_path_strip ha hRg hs hδ.le hδa _ (long_endpoint_mem b (by positivity))
  have hss : BesselAffineFrameStrip zs := by simpa only [zs,longEndpoint,if_true] using hstrip true
  have hes : BesselAffineFrameStrip ze := by simpa only [ze,longEndpoint,Bool.false_eq_true,if_false] using hstrip false
  have hsre : |zs.re|≤2 := abs_le.mpr ⟨hss.1,by linarith only [hss.2]⟩
  have here : |ze.re|≤2 := abs_le.mpr ⟨hes.1,by linarith only [hes.2]⟩
  have hmodel : ‖horizonLongModel ell R δ s‖≤B := horizon_long_model_bound ell hR1 hsre here
  have herror (b : Bool) :
      ‖besselFramePerturbationFrame (horizonCriticalScaled s R (longEndpoint b δ R))-
        horizonCriticalTransferLeadingFrame b (horizonCriticalScaled s R (longEndpoint b δ R))‖≤K/R := by
    simp_rw [horizon_critical_collar_affine]
    exact (long_endpoint_frame_error b ha hRg hs hδ.le hδa hT).trans_eq (by dsimp [K];ring)
  let U := longCoordinates s R δ (horizonCriticalCoefficient ell s R) (δ*R)
  have hU : ‖U-horizonCorrectedCoordinates ell R‖≤Cq/R := by
    simpa only [U,horizonCorrectedCoordinates,sub_add_eq_sub_sub] using hop
  apply framed_operator_error
    (horizonLongInner ell R δ s) (horizonLongModel ell R δ s) U (horizonCorrectedCoordinates ell R)
    (besselFramePerturbationFrame zs) (besselFramePerturbationFrame ze)
    (horizonCriticalTransferLeadingFrame true zs) (horizonCriticalTransferLeadingFrame false ze)
    (besselFramePerturbationInverse zs) (R:=R) (b:=besselAffineFrameBound)
    (f:=2*besselAffineFrameBound) (m:=M) (g:=B) (c:=Cq) (k:=K)
    hRp hBF.le (by positivity) hM.le hB.le hCq.le hK
  · intro v
    rw [horizon_long_inner_eq ell hell ha hRg hs hδ.le hδa]
    rfl
  · intro w
    simpa only [zs,ze] using horizon_corrected_model_intertwine ell R δ s w
  · exact bessel_frame_perturbation_inverse_right (bessel_affine_frame_strip_reflected_slit hss)
  · exact (bessel_affine_frame_operator_bounds hss).2
  · exact (bessel_affine_frame_operator_bounds hes).1
  · exact first_operator_bound (horizonFirstMatrix ell) hR1
  · exact hmodel
  · exact hU
  · simpa only [longEndpoint,if_true,zs] using herror true
  · simpa only [longEndpoint,Bool.false_eq_true,if_false,ze] using herror false


/-- Actual positive-period inner flow with explicit LEFT first variation.
The two derivative-row flips, actual inverse frame and both endpoint unit
errors are consumed. No eigenstate or desired transfer estimate is input. -/
theorem actual_horizon_inner_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0≤a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 8*(a+1)*δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖horizonLongInner ell R δ s-horizonLongModel ell R δ s‖≤C/R := by
  obtain ⟨δ,Rq,Cq,hδ,hδ1,hδa,hRq,hCq,hq⟩ := actual_horizon_critical_first_operator ell hell ha
  let K := 2*horizonCriticalTransferEndpointConstant/δ
  let M := 1+‖horizonFirstMatrix ell‖
  let B := 12*(Real.exp 2)^2*M
  let C := (2*besselAffineFrameBound*Cq+K*M+B*K)*besselAffineFrameBound
  have hK : 0≤K := by have hh:=horizon_critical_transfer_endpoint_constant_nonneg;dsimp [K];positivity
  have hM : 0<M := by dsimp [M];positivity
  have hB : 0<B := by dsimp [B];positivity
  have hBF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
  refine ⟨δ,max Rq (max (besselAffineFrameDiskCutoff a) (4/δ)),C,hδ,hδ1,hδa,
    hRq.trans_le (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro R hR s hs
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRd : 4/δ≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := hRq.trans_le hRqR
  have hR1 : 1≤R := (bessel_affine_frame_cutoff_scalar ha hRg).1
  have hT : 4≤δ*R := by have hh := (div_le_iff₀ hδ).mp hRd;nlinarith only [hh]
  exact horizon_inner_error_from_operator ell hell ha hRg hs hδ hδa hT hCq (hq R hRqR s hs)

end RWZ.QNMFirstCorrection
