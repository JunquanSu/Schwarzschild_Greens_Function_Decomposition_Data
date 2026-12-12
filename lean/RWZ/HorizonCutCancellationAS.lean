import RWZ.HorizonCutCancellationDenominator
import RWZ.GeneralASWalkEvaluationKernelPole

namespace RWZ.HorizonCutCancellation
open Complex Filter ExteriorJost
open scoped Topology

theorem AS_point (ell : ℕ) : latticePoint (removableASIndex ell)=waeAS ell :=
  (wae_as_resonant ell).symm

/-- The actual polar AS denominator has a finite limit,so its correctly
pole-cleared center is ZERO despite a nonzero horizon obstruction. -/
theorem actual_polar_AS_cleared_W_zero (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) :
    clearedW .polar ell hell σ (removableASIndex ell) (latticePoint (removableASIndex ell))=0 := by
  have hN := removable_as_index_positive ell hell
  haveI : NeBot (𝓝[rayDampingDomain σ] (waeAS ell)) :=
    strict_boundary_filter_neBot hσ (by rw [wae_as_damping ell hell hσ])
  have hc := (actual_cleared_W_analytic .polar ell hell hσ (removableASIndex ell)
    (removable_as_index_positive ell hell)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=rayDampingDomain σ))
  rw [AS_point] at hc
  have hfactor : Tendsto (fun s : ℂ => s-waeAS ell) (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const (waeAS ell) :
      Tendsto (fun s : ℂ => s-waeAS ell) (𝓝[rayDampingDomain σ] (waeAS ell)) _)
  have ht := hfactor.mul (wae_polar_W_limit ell hell hσ)
  simp only [zero_mul] at ht
  have hover := FrequencyContourMeromorphic.actual_germW_overlap .polar ell hell hσ
    (show (0:ℝ)<(removableASIndex ell:ℝ)/2 by positivity)
  rw [←lattice_real_coordinate,AS_point] at hover
  have heq : (fun s => (s-waeAS ell)*ContinuedUP.fullW .polar ell hell σ s)
      =ᶠ[𝓝[rayDampingDomain σ] (waeAS ell)] (clearedW .polar ell hell σ (removableASIndex ell)) := by
    filter_upwards [hover,self_mem_nhdsWithin] with s hs hsd
    have hne : s≠latticePoint (removableASIndex ell) := by
      intro he
      rw [he] at hsd
      change 0<(damping (latticePoint (removableASIndex ell)) σ).re at hsd
      rw [latticePoint,HorizonObstructionParity.lattice_damping_zero] at hsd
      linarith
    rw [actual_cleared_W_off_point .polar ell hell σ (removableASIndex ell) hne,
      AS_point,hs]
  simpa only [AS_point] using tendsto_nhds_unique hc (ht.congr' heq)

/-- A concrete ACTUAL physical counterexample to the invalid inference
cN!=0 implies nonzero pole-cleared full denominator. -/
theorem actual_polar_AS_counterexample (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) :
    horizonModeCoefficient .polar ell (removableASIndex ell)≠0 ∧
    clearedW .polar ell hell σ (removableASIndex ell) (latticePoint (removableASIndex ell))=0 :=
  ⟨HorizonObstructionParity.actual_polar_AS_nonzero ell hell,
    actual_polar_AS_cleared_W_zero ell hell hσ⟩

theorem actual_polar_AS_reduced_W_zero (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) : reducedW .polar ell hell σ (removableASIndex ell)=0 := by
  have h := actual_polar_AS_cleared_W_zero ell hell hσ
  rw [actual_cleared_W_center .polar ell hell hσ (removableASIndex ell)
    (removable_as_index_positive ell hell)] at h
  exact (mul_eq_zero.mp h).resolve_left (HorizonObstructionParity.actual_polar_AS_nonzero ell hell)

end RWZ.HorizonCutCancellation
