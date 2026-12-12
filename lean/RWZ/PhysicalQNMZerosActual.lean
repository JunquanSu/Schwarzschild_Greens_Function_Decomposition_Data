import RWZ.PhysicalQNMZerosSelection
import RWZ.PhysicalIncidenceN1

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- Facts about an ACTUAL selected zero, with quantitative errors and a
unique zero on the whole root disk. These are conclusions, not premises of
the physical existence theorem below. -/
structure RootFacts (ell : ℕ) (hell : 2≤ell) (n : ℕ) (C : ℝ) : Prop where
  projector_admitted : PhysicalIncidenceProjector.threshold .axial ell (height+2)≤realCenter n
  mem_disk : sPole ell hell n∈closedBall (PhysicalQNM.center n) radius
  zero : centeredFamily ell hell n (sPole ell hell n)=0
  simple : deriv (centeredFamily ell hell n) (sPole ell hell n)≠0
  displacement : ‖sPole ell hell n-PhysicalQNM.center n‖≤C/Real.sqrt (realCenter n)/(2*π)
  derivative_error : ‖deriv (centeredFamily ell hell n) (sPole ell hell n)-4*(π:ℂ)*I‖≤
    (1+16*π)*C/Real.sqrt (realCenter n)
  unique : ∀w∈closedBall (PhysicalQNM.center n) radius,
    centeredFamily ell hell n w=0 → w=sPole ell hell n

/-- UNCONDITIONAL actual high-overtone roots. The actual N1 whole-disk
estimate is consumed here; no desired matching/error/root bound is assumed. -/
theorem actual_unique_simple_zeros (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ, ∃C : ℝ, 0<C ∧ ∀n : ℕ, N0≤n → RootFacts ell hell n C := by
  obtain ⟨R0,C,_hR0,hC,hN1⟩ := PhysicalIncidenceN1.actual_plus_error ell hell width_pos
  obtain ⟨N0,hcut⟩ := index_cutoff ell R0 C
  refine ⟨N0,C,hC,?_⟩
  intro n hn
  obtain ⟨hR0,hP,_h1,hsmall⟩ := hcut n hn
  have hf := centeredFamily_analytic ell hell n hP
  have hb : ∀w∈closedBall (-(realCenter n:ℂ)) (height+2),
      ‖centeredFamily ell hell n w-model w‖≤C/Real.sqrt (realCenter n) := by
    intro w hw
    have hh := hN1 (realCenter n) hR0 w
      (show ‖w+(realCenter n:ℂ)‖≤height+2 by
        simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hw)
    simpa only [centeredFamily,family,model_floquet,PhysicalIncidenceN1.mu] using hh
  obtain ⟨z,hz,hfz,hsimple,hd,hu⟩ := model_perturbation_zero n
    (centeredFamily ell hell n) (C/Real.sqrt (realCenter n)) hf hsmall hb
  have heq := selected_eq_of_unique ell hell n hz hfz hu
  have hder := derivative_at_displaced_zero n (centeredFamily ell hell n) hf hb hz hd
  rw [←heq] at hz hfz hsimple hd hu hder
  exact ⟨hP,hz,hfz,hsimple,hd,by simpa only [mul_div_assoc] using hder,hu⟩

end RWZ.PhysicalQNMZeros
