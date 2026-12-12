import RWZ.NonLatticeCutPoleChartsPhysical

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Metric Complex ExteriorJost
open NegativeRadialCharts
open scoped Topology

theorem actual_bank_chart_tail (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hN : 0<β)
    (upper : Bool) {A : ℝ} (hA : 0<A) :
    ∃T : ℝ,∀t>T,
      spatialJost .axial ell (sign upper) (Bank.frequency β) (exteriorRayPoint A 0 (sign upper) t)=
        pullbackValue (multipoleL ell) β upper (exteriorRayPoint A 0 (sign upper) t) ∧
      deriv (spatialJost .axial ell (sign upper) (Bank.frequency β)) (exteriorRayPoint A 0 (sign upper) t)=
        pullbackFirst (multipoleL ell) β upper (exteriorRayPoint A 0 (sign upper) t) := by
  obtain ⟨T,hT⟩ := Bank.actual_spatial_bank_tail_rows ell hell hN hA (sign_cases upper)
  obtain ⟨Tr,hTr⟩ := eventually_atTop.mp
    ((NegativeRadialBank.actual_ray_rho_re_atBot hA (sign_cases upper)).eventually (eventually_lt_atBot (0:ℝ)))
  refine ⟨max T (max Tr 0),fun t ht=>?_⟩
  have ht0 : 0<t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
  have htr : Tr<t := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
  have hr := actual_rho_domain (ray_quadrant (upper:=upper) hA ht0)
  have hl := hTr t htr.le
  have hc := actual_left_rows (L:=multipoleL ell) (by linarith [multipole_L_bound ell hell]) hN hr hl
  have hb := hT t (lt_of_le_of_lt (le_max_left _ _) ht)
  simpa only [pullbackValue,pullbackFirst,hc.1,hc.2,Bank.pullbackValue,Bank.pullbackFirst,NegativeRadialBank.rayRho] using hb

end RWZ.NonLatticeCutPole.Charts
