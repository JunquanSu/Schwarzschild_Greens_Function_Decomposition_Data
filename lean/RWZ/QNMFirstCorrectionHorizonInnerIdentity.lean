import RWZ.QNMFirstCorrectionHorizonInnerFlow

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonLongFramed (ell : ℕ) (R δ : ℝ) (s : ℂ) :=
  horizonCriticalTransferJ.comp
    ((besselFramePerturbationFrame (horizonCriticalScaled s R (δ*R))).comp
      ((longCoordinates s R δ (horizonCriticalCoefficient ell s R) (δ*R)).comp
        ((besselFramePerturbationInverse (horizonCriticalScaled s R (-δ*R))).comp horizonCriticalTransferJ)))

/-- Literal SAME positive-period Peano flow, identified by both-row finite
ODE uniqueness. No horizon eigenstate, matching error or entry phase premise. -/
theorem horizon_long_left_eq (ell : ℕ) (hell : 2≤ell)
    {a R δ t : ℝ} {s : ℂ} (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) (ht : t∈window δ R) (v : RadialState) :
    horizonLongLeftState ell R δ s v t=
      longPropagator s R δ (horizonCriticalCoefficient ell s R) t
        (besselFramePerturbationInverse (horizonCriticalScaled s R (-δ*R)) (horizonCriticalTransferJ v)) := by
  have hRp := (bessel_affine_frame_cutoff_two_radius ha hR).1
  have hs0 : s ≠ 0 := by
    intro he
    have hh := (bessel_affine_frame_disk_ratio ha hR hs).1
    simp [he] at hh
    linarith
  let b := -δ*R
  let c := δ*R
  let d := besselAffineFrameDiskTangent s R
  let q := horizonCriticalCoefficient ell s R
  let U := horizonLongLeftState ell R δ s v
  let seed := besselFramePerturbationInverse (horizonCriticalScaled s R b) (horizonCriticalTransferJ v)
  let Y := fun u => longPropagator s R δ q u seed
  have hbc : b≤c := by dsimp [b,c];nlinarith only [hδ,hRp]
  have hstrip (u : ℝ) (hu : u∈Icc b c) : BesselAffineFrameStrip
      (besselAffineFramePoint (s/(R:ℂ)) d u) := long_path_strip ha hR hs hδ hδa u hu
  have hqc : ContinuousOn q (Icc b c) :=
    (horizon_critical_collar_coefficient_continuous ell hs0 hRp).continuousOn
  have hY (u : ℝ) (hu : u∈Icc b c) : HasDerivAt Y
      (d*(Y u).2,d*(Y u).1+horizonCriticalTransferWeight ell R s u*(Y u).1) u := by
    have hh := bessel_affine_frame_actual_two_row_ode (s/(R:ℂ)) d hbc hstrip hqc seed hu
    convert hh using 1
    apply Prod.ext
    · rfl
    · change d*(Y u).1+horizonCriticalTransferWeight ell R s u*(Y u).1 =
        d*(1+3/(4*(besselAffineFramePoint (s/(R:ℂ)) d u)^2)+q u)*(Y u).1
      rw [←bessel_affine_frame_disk_point_affine,←horizon_critical_collar_affine]
      dsimp [horizonCriticalTransferWeight,q,horizonCriticalCoefficient]
      ring
  have hinit : U b=Y b := by
    dsimp [U,Y,b,seed,longPropagator]
    rw [horizon_long_left_initial ell hRp δ s v,bessel_affine_frame_propagator_initial,
      ←bessel_affine_frame_disk_point_affine,←horizon_critical_collar_affine]
    apply (bessel_frame_perturbation_inverse_right _ _).symm
    rw [horizon_critical_collar_affine,bessel_affine_frame_disk_point_affine]
    exact bessel_affine_frame_strip_reflected_slit (hstrip (-δ*R) ⟨le_rfl,hbc⟩)
  have hT : 0≤t-b := sub_nonneg.mpr ht.1
  have hwindow (u : ℝ) (hu : u∈Icc 0 (t-b)) : b+u∈Icc b c := by
    constructor <;> dsimp [b,c] at * <;> linarith [hu.1,hu.2,ht.2]
  have hw : Continuous (fun u => horizonCriticalTransferWeight ell R s (b+u)) :=
    (horizon_critical_transfer_weight_continuous ell hRp s).comp (continuous_const.add continuous_id)
  have hq1 (u : ℝ) (_hu : u∈Icc 0 (t-b)) : HasDerivAt (fun x => (U (b+x)).1) (d*(U (b+u)).2) u := by
    have hh : HasDerivAt (fun x => (U x).1) (d*(U (b+u)).2) (b+u) :=
      (horizon_long_left_rows ell hell hRp δ s hs0 v (b+u)).fst
    simpa only [one_smul] using (hh.scomp u ((hasDerivAt_id u).const_add b))
  have hp1 (u : ℝ) (_hu : u∈Icc 0 (t-b)) : HasDerivAt (fun x => (U (b+x)).2)
      (d*(U (b+u)).1+horizonCriticalTransferWeight ell R s (b+u)*(U (b+u)).1) u := by
    have hh : HasDerivAt (fun x => (U x).2)
        (d*(U (b+u)).1+horizonCriticalTransferWeight ell R s (b+u)*(U (b+u)).1) (b+u) :=
      (horizon_long_left_rows ell hell hRp δ s hs0 v (b+u)).snd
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


theorem horizon_long_inner_eq (ell : ℕ) (hell : 2≤ell)
    {a R δ : ℝ} {s : ℂ} (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) :
    horizonLongInner ell R δ s=horizonLongFramed ell R δ s := by
  have hRp := (bessel_affine_frame_cutoff_two_radius ha hR).1
  have ht : δ*R∈window δ R := ⟨by nlinarith only [hδ,hRp],le_rfl⟩
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg horizonCriticalTransferJ (horizon_long_left_eq ell hell ha hR hs hδ hδa ht v)
  rw [horizon_long_left_terminal ell hRp δ s v,horizon_critical_transfer_J_twice] at he
  simpa only [longPropagator,besselAffineFramePropagator,longCoordinates,horizonLongFramed,
    ContinuousLinearMap.comp_apply,←bessel_affine_frame_disk_point_affine,horizon_critical_collar_affine] using he

end RWZ.QNMFirstCorrection
