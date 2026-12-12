import RWZ.QNMFirstCorrectionGeometry
import RWZ.ExteriorMatchingEndpointTransferClient

/-! Longer-window identification with the SAME actual selected UP state.
The finite-IVP method is adapted from the frozen short-window consumer;
no physical identity is assumed and no leading asymptotic is used here. -/
namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint
open scoped Topology

noncomputable def actualInitialCoordinates (ell : ℕ) (a R B δ : ℝ) (s : ℂ) : RadialState :=
  besselFramePerturbationInverse (affineBesselPoint s R (-δ*R))
    (transferState ell a R B s (-δ*R))

noncomputable def actualConstructor (ell : ℕ) (a R B δ : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  besselAffineFramePropagator (s/(R:ℂ)) (affineBesselSpeed s R) (-δ*R) (δ*R)
    (criticalCollarCoefficient ell s R) t
    (besselFramePerturbationInverse (affineBesselPoint s R (-δ*R))
      (transferState ell a R B s (-δ*R)))

theorem actual_constructor_eq (ell : ℕ) (hell : 2≤ell)
    {a R B δ t : ℝ} {s : ℂ} (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1)
    (ht : t∈window δ R) :
    actualConstructor ell a R B δ s t=transferState ell a R B s t := by
  have hRp := (bessel_affine_frame_cutoff_two_radius ha hR).1
  have hs0 : s ≠ 0 := by
    intro he
    have hn := (bessel_affine_frame_disk_ratio ha hR hs).1
    simp [he] at hn
    linarith
  let b := -δ*R
  let c := δ*R
  let d := affineBesselSpeed s R
  let z0 := s/(R:ℂ)
  let q := criticalCollarCoefficient ell s R
  let Y := actualConstructor ell a R B δ s
  have hbc : b ≤ c := by dsimp [b,c]; nlinarith only [hδ,hRp]
  have hstrip (u : ℝ) (hu : u ∈ Icc b c) : BesselAffineFrameStrip (besselAffineFramePoint z0 d u) := by
    change BesselAffineFrameStrip (besselAffineFramePoint (s/(R:ℂ)) (besselAffineFrameDiskTangent s R) u)
    exact long_path_strip ha hR hs hδ hδa u hu
  have hqc : ContinuousOn q (Icc b c) := (critical_collar_coefficient_continuous ell hell hRp hs0).continuousOn
  let v := besselFramePerturbationInverse (affineBesselPoint s R b) (transferState ell a R B s b)
  have hY (u : ℝ) (hu : u ∈ Icc b c) :
      HasDerivAt Y (d*(Y u).2,d*(Y u).1+affinePhysicalWeight ell s R u*(Y u).1) u := by
    have he := bessel_affine_frame_actual_two_row_ode z0 d hbc hstrip hqc v hu
    convert he using 1
    apply Prod.ext
    · rfl
    · change d*(Y u).1+affinePhysicalWeight ell s R u*(Y u).1 =
        d*(1+3/(4*(besselAffineFramePoint z0 d u)^2)+criticalCollarCoefficient ell s R u)*(Y u).1
      rw [affine_frame_point_dictionary,←coefficient_MAIN_dictionary]
      unfold affineActualPerturbation affinePhysicalWeight
      ring
  have hinit : Y b = transferState ell a R B s b := by
    dsimp [Y,actualConstructor]
    rw [bessel_affine_frame_propagator_initial,affine_frame_point_dictionary]
    exact bessel_frame_perturbation_inverse_right
      (by rw [←affine_frame_point_dictionary]; exact bessel_affine_frame_strip_reflected_slit (hstrip b ⟨le_refl b,hbc⟩)) _
  have hU : 0 ≤ t-b := sub_nonneg.mpr ht.1
  have htc : t≤c := ht.2
  have hwindow (u : ℝ) (hu : u ∈ Icc 0 (t-b)) : b+u ∈ Icc b c := by
    constructor <;> linarith [hu.1,hu.2,htc]
  have hw : Continuous (fun u => affinePhysicalWeight ell s R (b+u)) :=
    (affine_physical_weight_continuous ell hell hRp s).comp (continuous_const.add continuous_id)
  have hq1 (u : ℝ) (_hu : u ∈ Icc 0 (t-b)) :
      HasDerivAt (fun x => (transferState ell a R B s (b+x)).1) (d*(transferState ell a R B s (b+u)).2) u := by
    simpa only [one_smul] using ((transfer_physical_rows ell hell a B hRp hs0 (b+u)).1.scomp
      u ((hasDerivAt_id u).const_add b))
  have hp1 (u : ℝ) (_hu : u ∈ Icc 0 (t-b)) :
      HasDerivAt (fun x => (transferState ell a R B s (b+x)).2)
        (d*(transferState ell a R B s (b+u)).1+affinePhysicalWeight ell s R (b+u)*(transferState ell a R B s (b+u)).1) u := by
    simpa only [one_smul] using ((transfer_physical_rows ell hell a B hRp hs0 (b+u)).2.scomp
      u ((hasDerivAt_id u).const_add b))
  have hq2 (u : ℝ) (hu : u ∈ Icc 0 (t-b)) :
      HasDerivAt (fun x => (Y (b+x)).1) (d*(Y (b+u)).2) u := by
    have hy : HasDerivAt (fun x => (Y x).1) (d*(Y (b+u)).2) (b+u) := (hY (b+u) (hwindow u hu)).fst
    simpa only [one_smul] using (hy.scomp u ((hasDerivAt_id u).const_add b))
  have hp2 (u : ℝ) (hu : u ∈ Icc 0 (t-b)) :
      HasDerivAt (fun x => (Y (b+x)).2)
        (d*(Y (b+u)).1+affinePhysicalWeight ell s R (b+u)*(Y (b+u)).1) u := by
    have hy : HasDerivAt (fun x => (Y x).2)
        (d*(Y (b+u)).1+affinePhysicalWeight ell s R (b+u)*(Y (b+u)).1) (b+u) := (hY (b+u) (hwindow u hu)).snd
    simpa only [one_smul] using (hy.scomp u ((hasDerivAt_id u).const_add b))
  have he := interval_state_unique d hw hU hq1 hp1 hq2 hp2
    (by simpa only [add_zero] using Prod.ext_iff.mp hinit.symm)
  apply Prod.ext
  · simpa only [add_sub_cancel] using he.1.symm
  · simpa only [add_sub_cancel] using he.2.symm


end RWZ.QNMFirstCorrection
