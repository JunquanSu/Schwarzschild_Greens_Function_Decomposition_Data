import RWZ.HorizonCriticalTransferFlow

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonCriticalTransferFramed (ell : ℕ) (R : ℝ) (s : ℂ) (t : ℝ) :
    RadialState →L[ℂ] RadialState :=
  horizonCriticalTransferJ.comp
    ((besselAffineFrameDiskPropagator s R (horizonCriticalCoefficient ell s R) t).comp
      ((besselFramePerturbationInverse (horizonCriticalScaled s R (-sqrt R))).comp horizonCriticalTransferJ))

/-- Exact actual inner bridge for ANY initial vector, by finite-Icc ODE
uniqueness. No canonical H, horizon nonresonance, entry coefficient or
prescribed transition/error occurs among its hypotheses. -/
theorem horizon_critical_transfer_left_eq (ell : ℕ) (hell : 2≤ell)
    {a R t : ℝ} {s : ℂ} (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (ht : t∈Icc (-sqrt R) (sqrt R)) (v : RadialState) :
    horizonCriticalTransferLeftState ell R s v t=
      besselAffineFrameDiskPropagator s R (horizonCriticalCoefficient ell s R) t
        (besselFramePerturbationInverse (horizonCriticalScaled s R (-sqrt R)) (horizonCriticalTransferJ v)) := by
  have hRp := (bessel_affine_frame_cutoff_two_radius ha hR).1
  have hs0 : s ≠ 0 := by
    intro he
    have hh := (bessel_affine_frame_disk_ratio ha hR hs).1
    simp [he] at hh
    linarith
  let b := -sqrt R
  let c := sqrt R
  let d := besselAffineFrameDiskTangent s R
  let q := horizonCriticalCoefficient ell s R
  let U := horizonCriticalTransferLeftState ell R s v
  let seed := besselFramePerturbationInverse (horizonCriticalScaled s R b) (horizonCriticalTransferJ v)
  let Y := fun u => besselAffineFrameDiskPropagator s R q u seed
  have hY (u : ℝ) (hu : u∈Icc b c) : HasDerivAt Y
      (d*(Y u).2,d*(Y u).1+horizonCriticalTransferWeight ell R s u*(Y u).1) u := by
    have hqc : ContinuousOn q (Icc (-sqrt R) (sqrt R)) :=
      (horizon_critical_collar_coefficient_continuous ell hs0 hRp).continuousOn
    have hh := bessel_affine_frame_disk_actual_ode ha hR hs hqc seed hu
    convert hh using 1
    apply Prod.ext
    · rfl
    · change d*(Y u).1+horizonCriticalTransferWeight ell R s u*(Y u).1 =
        d*(1+3/(4*(besselAffineFrameDiskPoint s R u)^2)+q u)*(Y u).1
      rw [←horizon_critical_collar_affine]
      dsimp [horizonCriticalTransferWeight,q,horizonCriticalCoefficient]
      ring
  have hinit : U b=Y b := by
    dsimp [U,Y,b,seed]
    rw [horizon_critical_transfer_left_initial ell hRp s v,bessel_affine_frame_disk_initial,
      ←horizon_critical_collar_affine]
    exact (bessel_frame_perturbation_inverse_right
      (bessel_affine_frame_strip_reflected_slit (horizon_critical_collar_affine_strip ha hR hs
        (by simp [abs_of_nonneg (sqrt_nonneg R)]))) _).symm
  have hT : 0≤t-b := sub_nonneg.mpr ht.1
  have hwindow (u : ℝ) (hu : u∈Icc 0 (t-b)) : b+u∈Icc b c := by
    constructor <;> dsimp [b,c] at * <;> linarith [hu.1,hu.2,ht.2]
  have hw : Continuous (fun u => horizonCriticalTransferWeight ell R s (b+u)) :=
    (horizon_critical_transfer_weight_continuous ell hRp s).comp (continuous_const.add continuous_id)
  have hq1 (u : ℝ) (_hu : u∈Icc 0 (t-b)) : HasDerivAt (fun x => (U (b+x)).1) (d*(U (b+u)).2) u := by
    have hh : HasDerivAt (fun x => (U x).1) (d*(U (b+u)).2) (b+u) :=
      (horizon_critical_transfer_actual_rows ell hell hRp s hs0 v (b+u)).fst
    simpa only [one_smul] using (hh.scomp u ((hasDerivAt_id u).const_add b))
  have hp1 (u : ℝ) (_hu : u∈Icc 0 (t-b)) : HasDerivAt (fun x => (U (b+x)).2)
      (d*(U (b+u)).1+horizonCriticalTransferWeight ell R s (b+u)*(U (b+u)).1) u := by
    have hh : HasDerivAt (fun x => (U x).2)
        (d*(U (b+u)).1+horizonCriticalTransferWeight ell R s (b+u)*(U (b+u)).1) (b+u) :=
      (horizon_critical_transfer_actual_rows ell hell hRp s hs0 v (b+u)).snd
    simpa only [one_smul] using (hh.scomp u ((hasDerivAt_id u).const_add b))
  have hq2 (u : ℝ) (hu : u∈Icc 0 (t-b)) : HasDerivAt (fun x => (Y (b+x)).1) (d*(Y (b+u)).2) u := by
    have hh : HasDerivAt (fun x => (Y x).1) (d*(Y (b+u)).2) (b+u) := (hY (b+u) (hwindow u hu)).fst
    simpa only [one_smul] using (hh.scomp u ((hasDerivAt_id u).const_add b))
  have hp2 (u : ℝ) (hu : u∈Icc 0 (t-b)) : HasDerivAt (fun x => (Y (b+x)).2)
      (d*(Y (b+u)).1+horizonCriticalTransferWeight ell R s (b+u)*(Y (b+u)).1) u := by
    have hh : HasDerivAt (fun x => (Y x).2)
        (d*(Y (b+u)).1+horizonCriticalTransferWeight ell R s (b+u)*(Y (b+u)).1) (b+u) := (hY (b+u) (hwindow u hu)).snd
    simpa only [one_smul] using (hh.scomp u ((hasDerivAt_id u).const_add b))
  have he := ExteriorMatchingEndpoint.interval_state_unique d hw hT hq1 hp1 hq2 hp2
    (by simpa only [add_zero] using Prod.ext_iff.mp hinit)
  apply Prod.ext
  · simpa only [add_sub_cancel] using he.1
  · simpa only [add_sub_cancel] using he.2

theorem horizon_critical_transfer_flow_eq (ell : ℕ) (hell : 2≤ell)
    {a R t : ℝ} {s : ℂ} (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (ht : t∈Icc (-sqrt R) (sqrt R)) :
    horizonCriticalTransferFlow ell R s (horizonCriticalTransferTime R t)=horizonCriticalTransferFramed ell R s t := by
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg horizonCriticalTransferJ (horizon_critical_transfer_left_eq ell hell ha hR hs ht v)
  simpa only [horizonCriticalTransferLeftState,horizonCriticalTransferPeriodState,
    horizon_critical_transfer_J_twice,horizonCriticalTransferFramed,ContinuousLinearMap.comp_apply] using he

theorem horizon_critical_transfer_inner_eq (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} {s : ℂ} (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) :
    horizonCriticalInnerOperator ell R s=horizonCriticalTransferFramed ell R s (sqrt R) := by
  have he := horizon_critical_transfer_flow_eq ell hell ha hR hs
    (show sqrt R∈Icc (-sqrt R) (sqrt R) from ⟨by linarith [sqrt_nonneg R],le_rfl⟩)
  rw [horizon_critical_transfer_end_time (bessel_affine_frame_cutoff_two_radius ha hR).1] at he
  exact he

end RWZ
