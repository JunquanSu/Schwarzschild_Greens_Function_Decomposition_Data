import RWZ.NonASStripIncidenceBase

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex ExteriorJost
open scoped Topology ComplexConjugate

/-- The actual opposite-bank reduced source incidences are conjugates.
No nonzero strength or matching premise is used. -/
theorem actual_reducedW_conjugate (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N) :
    HorizonCutCancellation.reducedW .axial ell hell (-1) N=
      conj (HorizonCutCancellation.reducedW .axial ell hell 1 N) := by
  have hv : 0<(N:ℝ)/2 := by positivity
  have hc : (((N:ℝ)/2:ℝ):ℂ)=(N:ℂ)/2 := by push_cast;rfl
  have hh := nia_density_horizon_real .axial ell hell ((N:ℝ)/2) 0
  have hu := nia_density_real_up_banks .axial ell hell hv 0
  rw [hc] at hh hu
  have hs : HorizonCutCancellation.latticePoint N= -((N:ℂ)/2) := by
    unfold HorizonCutCancellation.latticePoint
    ring
  unfold HorizonCutCancellation.reducedW
  rw [hs]
  unfold RWZ.wronskian
  rw [map_sub,map_mul,map_mul,hh.1,hh.2,hu.1,hu.2]

theorem actual_both_Delta_zero_of_plus_zero (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    (hD : HorizonCutCancellation.reducedW .axial ell hell 1 N=0) (upper : Bool) :
    HorizonCutCancellation.reducedW .axial ell hell (NegativeRadialCharts.sign upper) N=0 := by
  cases upper with
  | false =>
    change HorizonCutCancellation.reducedW .axial ell hell (-1) N=0
    rw [actual_reducedW_conjugate ell hell hN,hD,map_zero]
  | true => exact hD

end RWZ.NonASStripIncidence
