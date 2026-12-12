import RWZ.ContinuedUP

namespace RWZ.ContinuedUP
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

theorem state_strict_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => state p ell σ s X) (rayDampingDomain σ) := by
  have hi := outgoing_parameter_holomorphic p ell hell (by norm_num : (0:ℝ)<1) hσ 0
  have hP := physical_radial_propagator_entire (physical_potential_properties p ell hell).1 1 X
  have hc (v : RadialState) : Differentiable ℂ
      (fun s => physicalRadialPropagator (physicalPotential p ell) s 1 X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  intro s hs
  have hh := ((hi.1 s hs).smul ((hc (1,0)).analyticAt s)).add
    ((hi.2 s hs).smul ((hc (0,1)).analyticAt s))
  convert hh using 1
  funext t
  exact physical_radial_propagator_columns (physicalPotential p ell) t 1 X _ _

theorem value_strict_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => value p ell σ s X) (rayDampingDomain σ) := by
  intro s hs
  exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (state p ell σ s X)).comp
    (f:=fun t : ℂ => state p ell σ t X) (state_strict_analytic p ell hell hσ X s hs)

theorem first_strict_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => first p ell σ s X) (rayDampingDomain σ) := by
  intro s hs
  exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (state p ell σ s X)).comp
    (f:=fun t : ℂ => state p ell σ t X) (state_strict_analytic p ell hell hσ X s hs)

theorem state_closed_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (X : ℝ) :
    ContinuousOn (fun s => state p ell σ s X) (closedRayDamping σ) := by
  have hi := outgoing_closed_parameter_continuous p ell hell (by norm_num : (0:ℝ)<1) hσ 0
  have hP := physical_radial_propagator_entire (physical_potential_properties p ell hell).1 1 X
  have hc (v : RadialState) : Continuous
      (fun s => physicalRadialPropagator (physicalPotential p ell) s 1 X v) :=
    (show Differentiable ℂ _ from fun s => (hP s).clm_apply (differentiableAt_const v)).continuous
  apply ((hi.1.smul (hc (1,0)).continuousOn).add (hi.2.smul (hc (0,1)).continuousOn)).congr
  intro s _
  exact physical_radial_propagator_columns (physicalPotential p ell) s 1 X _ _

theorem strict_subset_closed (σ : ℝ) : rayDampingDomain σ ⊆ closedRayDamping σ := by
  intro s hs
  refine ⟨hs.le,?_⟩
  intro he
  have hh : 0 < (damping (0:ℂ) σ).re := by simpa only [he] using hs
  norm_num [damping] at hh

/-- Actual global state boundary limit from its strict bank, with the
same separately constructed closed-bank seed at the limit parameter. -/
theorem state_strict_boundary_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X : ℝ) :
    Tendsto (fun t => state p ell σ t X) (𝓝[rayDampingDomain σ] s)
      (𝓝 (state p ell σ s X)) :=
  ((state_closed_continuous p ell hell hσ X s ⟨hd,hs⟩).mono (strict_subset_closed σ)).tendsto

/-- Concrete nonvacuous lateral sequence inherited from the actual
ExteriorJost domain: k=i*s approaches the frequency side labelled sigma. -/
theorem state_strictApproach_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X : ℝ) :
    Tendsto (fun n => state p ell σ (strictApproach σ s n) X) atTop
      (𝓝 (state p ell σ s X)) := by
  have ht : Tendsto (strictApproach σ s) atTop (𝓝[rayDampingDomain σ] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨strict_approach_tendsto σ s,
      Eventually.of_forall (strict_approach_mem hσ hd)⟩
  exact (state_strict_boundary_limit p ell hell hσ hs hd X).comp ht

theorem boundary_filter_nontrivial {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hd : 0 ≤ (damping s σ).re) : NeBot (𝓝[rayDampingDomain σ] s) :=
  strict_boundary_filter_neBot hσ hd

end RWZ.ContinuedUP

#print axioms RWZ.ContinuedUP.state_strict_analytic
#print axioms RWZ.ContinuedUP.state_closed_continuous
#print axioms RWZ.ContinuedUP.state_strictApproach_limit
