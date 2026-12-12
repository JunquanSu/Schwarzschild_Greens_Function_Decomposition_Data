import RWZ.NegativeRadialChartsPhysical

namespace RWZ.NegativeRadialCharts
open Set Filter Metric Complex ExteriorJost
open scoped Topology

theorem ray_quadrant {upper : Bool} {A t : ℝ} (hA : 0<A) (ht : 0<t) :
    exteriorRayPoint A 0 (sign upper) t∈quadrant upper := by
  constructor
  · simpa [exteriorRightHalfPlane,exterior_ray_re] using hA
  · cases upper <;> simp [domain,sign,exterior_ray_im] <;> linarith

/-- The actual physical UP tail is this actual whole-halfplane chart,
with the previously derived bank phase retained. -/
theorem actual_bank_chart_tail (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    (upper : Bool) {A : ℝ} (hA : 0<A) :
    ∃T : ℝ,∀t>T,
      spatialJost .axial ell (sign upper) (NegativeRadialBank.frequency N) (exteriorRayPoint A 0 (sign upper) t)=
        pullbackValue (multipoleL ell) N upper (exteriorRayPoint A 0 (sign upper) t) ∧
      deriv (spatialJost .axial ell (sign upper) (NegativeRadialBank.frequency N)) (exteriorRayPoint A 0 (sign upper) t)=
        pullbackFirst (multipoleL ell) N upper (exteriorRayPoint A 0 (sign upper) t) := by
  obtain ⟨T,hT⟩ := NegativeRadialBank.actual_RW_bank_negative_radial_identification ell hell hN hA (sign_cases upper)
  obtain ⟨Tr,hTr⟩ := eventually_atTop.mp
    ((NegativeRadialBank.actual_ray_rho_re_atBot hA (sign_cases upper)).eventually (eventually_lt_atBot (0:ℝ)))
  refine ⟨max T (max Tr 0),fun t ht=>?_⟩
  have ht0 : 0<t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
  have htr : Tr<t := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
  have hr := actual_rho_domain (ray_quadrant (upper:=upper) hA ht0)
  have hl := hTr t htr.le
  have hc := actual_left_rows (L:=multipoleL ell) (by linarith [multipole_L_bound ell hell]) hN hr hl
  have hb := hT t (lt_of_le_of_lt (le_max_left _ _) ht)
  simpa only [pullbackValue,pullbackFirst,hc.1,hc.2,NegativeRadialBank.rayRho] using hb

end RWZ.NegativeRadialCharts
