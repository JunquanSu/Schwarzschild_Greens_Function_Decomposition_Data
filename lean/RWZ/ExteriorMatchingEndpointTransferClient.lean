import RWZ.ExteriorMatchingEndpointTransferBank
import RWZ.ExteriorMatchingEndpointTransferUnique
import RWZ.BesselAffineFramePerturbationFlow
import RWZ.BesselAffineFramePerturbationGeometry
import RWZ.CriticalCollarPotentialODE

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

theorem fixed_collar_MAIN_dictionary (R t : ℝ) : fixedCollarPoint R t = criticalCollarPoint R t := by
  unfold fixedCollarPoint criticalCollarPoint criticalExteriorDomainPoint
  ring
theorem affine_collar_MAIN_dictionary (s : ℂ) (R t : ℝ) : affineBesselPoint s R t = criticalCollarScaled s R t := by
  unfold affineBesselPoint criticalCollarScaled
  ring
theorem coefficient_MAIN_dictionary (ell : ℕ) (s : ℂ) (R t : ℝ) :
    affineActualPerturbation ell s R t = criticalCollarCoefficient ell s R t := by
  unfold affineActualPerturbation criticalCollarCoefficient
  rw [fixed_collar_MAIN_dictionary,affine_collar_MAIN_dictionary]

theorem affine_frame_point_dictionary (s : ℂ) (R t : ℝ) :
    besselAffineFramePoint (s/(R:ℂ)) (affineBesselSpeed s R) t = affineBesselPoint s R t := by
  unfold besselAffineFramePoint affineBesselPoint affineBesselSpeed
  ring

/-- The affine comparison constructor is initialized by the EXACT
physical state, via the actual frame inverse. No leading coefficient
or physical entry-germ selection is inserted as an assumption. -/
noncomputable def physicalAffineConstructor (ell : ℕ) (a R B : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  besselAffineFramePropagator (s/(R:ℂ)) (affineBesselSpeed s R)
    (-Real.sqrt R) (Real.sqrt R) (criticalCollarCoefficient ell s R) t
    (besselFramePerturbationInverse (affineBesselPoint s R (-Real.sqrt R))
      (transferState ell a R B s (-Real.sqrt R)))

/-- Actual physical solution = actual affine-frame ordered constructor,
on the WHOLE fixed window and frequency disk. W supplies a frame inverse;
physical selection comes from the independently constructed initial state
and finite-window ODE uniqueness, not from W alone. -/
theorem physical_affine_constructor_eq (ell : ℕ) (hell : 2 ≤ ell)
    {a R B t : ℝ} {s : ℂ} (ha : 0 ≤ a) (hR : besselAffineFrameDiskCutoff a ≤ R)
    (hs : ‖s+(R:ℂ)‖ ≤ a) (ht : t ∈ Icc (-Real.sqrt R) (Real.sqrt R)) :
    physicalAffineConstructor ell a R B s t = transferState ell a R B s t := by
  have hRp := (bessel_affine_frame_cutoff_two_radius ha hR).1
  have hs0 : s ≠ 0 := by
    intro he
    have hn := (bessel_affine_frame_disk_ratio ha hR hs).1
    simp [he] at hn
    linarith
  let b := -Real.sqrt R
  let c := Real.sqrt R
  let d := affineBesselSpeed s R
  let z0 := s/(R:ℂ)
  let q := criticalCollarCoefficient ell s R
  let Y := physicalAffineConstructor ell a R B s
  have hbc : b ≤ c := by dsimp [b,c]; linarith [Real.sqrt_nonneg R]
  have hstrip (u : ℝ) (hu : u ∈ Icc b c) : BesselAffineFrameStrip (besselAffineFramePoint z0 d u) := by
    rw [affine_frame_point_dictionary]
    change BesselAffineFrameStrip (besselAffineFrameDiskPoint s R u)
    exact bessel_affine_frame_disk_strip ha hR hs (abs_le.mpr hu)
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
    dsimp [Y,physicalAffineConstructor]
    rw [bessel_affine_frame_propagator_initial,affine_frame_point_dictionary]
    exact bessel_frame_perturbation_inverse_right
      (by rw [←affine_frame_point_dictionary]; exact bessel_affine_frame_strip_reflected_slit (hstrip b ⟨le_refl b,hbc⟩)) _
  have hU : 0 ≤ t-b := sub_nonneg.mpr ht.1
  have hwindow (u : ℝ) (hu : u ∈ Icc 0 (t-b)) : b+u ∈ Icc b c := by
    constructor <;> linarith [hu.1,hu.2,ht.2]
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

end RWZ.ExteriorMatchingEndpoint
