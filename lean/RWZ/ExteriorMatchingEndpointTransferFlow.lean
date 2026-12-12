import RWZ.ExteriorMatchingEndpointTransferSeed

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def affinePhysicalWeight (ell : ℕ) (s : ℂ) (R t : ℝ) : ℂ :=
  affineBesselSpeed s R*(exteriorPotential .axial ell (fixedCollarPoint R t)/s^2)

theorem affine_physical_weight_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {R : ℝ} (hR : 0 < R) (s : ℂ) : Continuous (affinePhysicalWeight ell s R) := by
  apply continuous_const.mul
  apply Continuous.div_const
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ContinuousAt.comp (f := fixedCollarPoint R)
    (exterior_potential_analytic .axial ell hell _ (fixed_collar_physical R t hR)).continuousAt
    (by unfold fixedCollarPoint; fun_prop)

theorem transfer_physical_rows (ell : ℕ) (hell : 2 ≤ ell) (a B : ℝ)
    {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => (transferState ell a R B s u).1)
      (affineBesselSpeed s R*(transferState ell a R B s t).2) t ∧
    HasDerivAt (fun u => (transferState ell a R B s u).2)
      (affineBesselSpeed s R*(transferState ell a R B s t).1+
       affinePhysicalWeight ell s R t*(transferState ell a R B s t).1) t := by
  have hr := transfer_state_rows ell hell a B hR hs t
  refine ⟨hr.1,?_⟩
  convert hr.2 using 1
  unfold affinePhysicalWeight affineActualPerturbation
  ring

/-- Actual physical affine initial-value flow from ANY starting t0.
It is a constructed ordered propagator with the actual complex RW
coefficient, not an assumed physical matching map. -/
theorem transfer_actual_flow (ell : ℕ) (hell : 2 ≤ ell) (a B : ℝ)
    {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : s ≠ 0) (t0 u : ℝ) (hu : 0 ≤ u) :
    propagationSeries (horizonMonodromyGenerator (affineBesselSpeed s R)
      (fun v => affinePhysicalWeight ell s R (t0+v))) u (transferState ell a R B s t0) =
        transferState ell a R B s (t0+u) := by
  have hw : Continuous (fun v => affinePhysicalWeight ell s R (t0+v)) :=
    (affine_physical_weight_continuous ell hell hR s).comp (continuous_const.add continuous_id)
  have hq (v : ℝ) : HasDerivAt (fun w => (transferState ell a R B s (t0+w)).1)
      (affineBesselSpeed s R*(transferState ell a R B s (t0+v)).2) v := by
    simpa only [one_smul] using ((transfer_physical_rows ell hell a B hR hs (t0+v)).1.scomp
      v ((hasDerivAt_id v).const_add t0))
  have hp (v : ℝ) : HasDerivAt (fun w => (transferState ell a R B s (t0+w)).2)
      (affineBesselSpeed s R*(transferState ell a R B s (t0+v)).1+
       affinePhysicalWeight ell s R (t0+v)*(transferState ell a R B s (t0+v)).1) v := by
    simpa only [one_smul] using ((transfer_physical_rows ell hell a B hR hs (t0+v)).2.scomp
      v ((hasDerivAt_id v).const_add t0))
  have he := horizon_floquet_propagation_unique (affineBesselSpeed s R) hw hq hp u hu
  simpa only [add_zero,Prod.mk.eta] using he

end RWZ.ExteriorMatchingEndpoint
