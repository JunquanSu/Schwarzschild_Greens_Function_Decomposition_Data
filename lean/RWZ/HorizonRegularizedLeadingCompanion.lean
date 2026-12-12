import RWZ.HorizonPeriodLeading
import RWZ.PhysicalIncidenceProjectorHorizon

namespace RWZ
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def horizonRegularizedLeadingE (s : ℂ) (R : ℝ) : ℂ :=
  Complex.exp (s*((1/R:ℝ):ℂ))

noncomputable def horizonRegularizedLeadingV2 (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) : ℂ :=
  (PhysicalIncidenceProjector.companion .axial ell hell (1/R) s).2

noncomputable def horizonRegularizedLeadingMass (ell : ℕ) : ℝ :=
  potentialMass (physicalPotential .axial ell)

theorem horizon_regularized_leading_mass_nonneg (ell : ℕ) :
    0≤horizonRegularizedLeadingMass ell := integral_nonneg (fun _ => abs_nonneg _)

theorem horizon_regularized_leading_E_ne_zero (s : ℂ) (R : ℝ) :
    horizonRegularizedLeadingE s R≠0 := Complex.exp_ne_zero _

theorem horizon_regularized_leading_E_dictionary (s : ℂ) (R : ℝ) :
    horizonRegularizedLeadingE s R=Complex.exp (-s*(-(1/(R:ℂ)))) := by
  unfold horizonRegularizedLeadingE
  congr 1
  push_cast
  ring

/-- A rate for the ACTUAL companion second row, before the coarse1/2
relaxation in the frozen nonvanishing theorem. -/
theorem horizon_regularized_leading_companion_error
    (ell : ℕ) (hell : 2≤ell) {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈closedBall (-(R:ℂ)) a) :
    ‖horizonRegularizedLeadingV2 ell hell R s/horizonRegularizedLeadingE s R+1‖≤
      8*horizonRegularizedLeadingMass ell/R := by
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hs
  have hm : 0<(-s).re := by simpa using neg_pos.mpr hd.2.2.1
  have hQ0 := horizon_regularized_leading_mass_nonneg ell
  have h4 : 4*potentialMass (horizonArcExpansion .axial ell hell).V≤‖-s‖ := by
    rw [horizon_state_bounds_expansion_potential,norm_neg]
    change 4*horizonRegularizedLeadingMass ell≤‖s‖
    have hh : 8*horizonRegularizedLeadingMass ell≤‖s‖ := hd.2.2.2.2
    linarith
  have hp := horizon_hatted_unit_derivative_error (horizonArcExpansion .axial ell hell)
    (horizon_state_bounds_expansion_integrable .axial ell hell) hm h4 (-1/R)
  have hx : ((-1/R:ℝ):ℂ)=-((1/R:ℝ):ℂ) := by push_cast; ring
  have hex : (-s)*((-1/R:ℝ):ℂ)=s*((1/R:ℝ):ℂ) := by rw [hx]; ring
  rw [hex,norm_neg,horizon_state_bounds_expansion_potential] at hp
  have he : horizonRegularizedLeadingV2 ell hell R s/horizonRegularizedLeadingE s R+1=
      -(deriv (canonicalHorizon (horizonArcExpansion .axial ell hell) (-s)) (-1/R)/
        ((-s)*horizonRegularizedLeadingE s R)-1) := by
    dsimp [horizonRegularizedLeadingV2,PhysicalIncidenceProjector.companion,horizonFloquetCanonicalState]
    rw [show -(1/R:ℝ)=-1/R by ring]
    field_simp [hd.2.2.2.1,horizon_regularized_leading_E_ne_zero s R]
    ring
  rw [he,norm_neg]
  apply hp.trans
  have hRo : horizonCriticalOuterLegCutoff a≤R := by
    unfold horizonCriticalOuterLegCutoff
    linarith [hd.2.1]
  have hn : ‖s+(R:ℂ)‖≤a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hsn := (horizon_critical_outer_leg_disk ha.le hRo hn).2.1
  have hden : 0<R/2 := by linarith [hd.1]
  exact (div_le_div_of_nonneg_left (by positivity : 0≤4*horizonRegularizedLeadingMass ell)
    hden hsn).trans_eq (by unfold horizonRegularizedLeadingMass; ring)

end RWZ
