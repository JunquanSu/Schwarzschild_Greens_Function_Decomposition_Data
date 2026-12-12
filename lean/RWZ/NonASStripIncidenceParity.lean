import RWZ.NonASStripIncidenceActual
import RWZ.RegularizedIncidenceParityOverlap

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex OriginRadialLog ExteriorJost
open scoped Topology

/-- The correctly FILLED pole-cleared actual Wronskians have the same
center on both parities. This follows from actual strict-bank parity and
continuity, with no division at the AS point. -/
theorem actual_cleared_W_center_parity (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N) :
    HorizonCutCancellation.clearedW .polar ell hell σ N (HorizonCutCancellation.latticePoint N)=
      HorizonCutCancellation.clearedW .axial ell hell σ N (HorizonCutCancellation.latticePoint N) := by
  let s₀ := HorizonCutCancellation.latticePoint N
  have hd : 0≤(damping s₀ σ).re := by simp [s₀,HorizonCutCancellation.latticePoint,damping,speed,Complex.mul_re,Complex.div_re]
  have ht : Tendsto (strictApproach σ s₀) atTop (𝓝[rayDampingDomain σ] s₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨strict_approach_tendsto σ s₀,
      Eventually.of_forall (strict_approach_mem hσ hd)⟩
  have hz := FrequencyContourMeromorphic.actual_germW_overlap .polar ell hell hσ (show 0<(N:ℝ)/2 by positivity)
  have hr := FrequencyContourMeromorphic.actual_germW_overlap .axial ell hell hσ (show 0<(N:ℝ)/2 by positivity)
  rw [←HorizonCutCancellation.lattice_real_coordinate N] at hz hr
  have he : ∀ᶠn : ℕ in atTop,
      HorizonCutCancellation.clearedW .polar ell hell σ N (strictApproach σ s₀ n)=
        HorizonCutCancellation.clearedW .axial ell hell σ N (strictApproach σ s₀ n) := by
    filter_upwards [ht.eventually hz,ht.eventually hr] with n hz hr
    have hn : strictApproach σ s₀ n≠s₀ := by
      intro hh
      have hc := strict_approach_mem hσ hd n
      rw [hh] at hc
      have he : (damping s₀ σ).re=0 := by simp [s₀,HorizonCutCancellation.latticePoint,damping,speed,Complex.mul_re,Complex.div_re]
      exact (ne_of_gt (show 0<(damping s₀ σ).re from hc)) he
    rw [HorizonCutCancellation.actual_cleared_W_off_point .polar ell hell σ N hn,
      HorizonCutCancellation.actual_cleared_W_off_point .axial ell hell σ N hn,hz,hr,
      RegularizedIncidenceParity.actual_W_strict_parity ell hell hσ (strict_approach_mem hσ hd n)]
  have hZ := (HorizonCutCancellation.actual_cleared_W_analytic .polar ell hell hσ N hN).continuousAt.tendsto.comp
    (strict_approach_tendsto σ s₀)
  have hR := (HorizonCutCancellation.actual_cleared_W_analytic .axial ell hell hσ N hN).continuousAt.tendsto.comp
    (strict_approach_tendsto σ s₀)
  exact tendsto_nhds_unique (hZ.congr' he) hR

/-- BOTH physical parities, BOTH NIA banks, and ALL positive integers other
than the actual AS index. No desired source incidence or bound is assumed. -/
theorem actual_reducedW_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N) (hAS : N≠removableASIndex ell) :
    HorizonCutCancellation.reducedW p ell hell σ N≠0 := by
  cases p with
  | axial => exact actual_axial_reducedW_nonzero ell hell hσ hN hAS
  | polar =>
    apply (HorizonCutCancellation.actual_nonAS_cleared_W_nonzero_iff .polar ell hell hσ N hN hAS).mp
    rw [actual_cleared_W_center_parity ell hell hσ hN]
    exact (HorizonCutCancellation.actual_nonAS_cleared_W_nonzero_iff .axial ell hell hσ N hN hAS).mpr
      (actual_axial_reducedW_nonzero ell hell hσ hN hAS)

end RWZ.NonASStripIncidence
