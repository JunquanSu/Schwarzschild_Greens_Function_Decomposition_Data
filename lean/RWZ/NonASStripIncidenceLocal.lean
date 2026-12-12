import RWZ.NonASStripIncidenceCoordinates
import RWZ.NonASStripIncidenceLocalGeometry

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex OriginRadialLog
open scoped Topology

/-- The SAME actual nonzero logarithmic coefficient gives the actual UP
chart on both entire small half-disks. The explicit model rows are analytic
at the positive radial boundary as well, which is essential for the later
boundary comparison; raw assigned UP values on that boundary are not used. -/
theorem actual_origin_two_chart_coordinates {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    ∃δ : ℝ,0<δ ∧ ∃a b : ℂ,b≠0 ∧ ∀upper : Bool,
      AnalyticOnNhd ℂ (modelValue L N upper a b) (slitDomain δ) ∧
      AnalyticOnNhd ℂ (modelFirst L N upper a b) (slitDomain δ) ∧
      EqOn (NegativeRadialCharts.value L N upper) (modelValue L N upper a b) (halfDisk δ upper) ∧
      EqOn (NegativeRadialCharts.first L N upper) (modelFirst L N upper a b) (halfDisk δ upper) := by
  obtain ⟨δ₀,hδ₀,a,b,hb,hcoord⟩ := actual_negative_origin_coordinates hL hN
  obtain ⟨δ₁,hδ₁,hlocal⟩ := actual_local_disk L (nu N)
  obtain ⟨δ₂,hδ₂,hbasis⟩ := actual_three_branch_bases L (nu N)
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0<δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hs (r : ℂ) (hr : r∈slitDomain δ) := hlocal r
    (lt_of_lt_of_le (mem_ball_zero_iff.mp hr.1) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hB (upper : Bool) (r : ℂ) (hr : r∈slitDomain δ) : BasisFacts L (nu N) (localBranch L N upper) r := by
    have hh := (hbasis r (lt_of_lt_of_le (mem_ball_zero_iff.mp hr.1)
      (le_trans (min_le_right _ _) (min_le_right _ _)))).2 hr.2
    cases upper
    · exact hh.2
    · exact hh.1
  have hmv (upper : Bool) : AnalyticOnNhd ℂ (modelValue L N upper a b) (slitDomain δ) := by
    apply DifferentiableOn.analyticOnNhd _ (slit_domain_open δ)
    intro r hr
    have hh := hs r hr
    have hR := regular_value_hasDeriv L (nu N) hh.1 (Complex.slitPlane_ne_zero hr.2) hh.2.2.1
    exact ((hR.const_mul a).add ((hB upper r hr).1.const_mul b)).differentiableAt.differentiableWithinAt
  have hmf (upper : Bool) : AnalyticOnNhd ℂ (modelFirst L N upper a b) (slitDomain δ) := by
    apply DifferentiableOn.analyticOnNhd _ (slit_domain_open δ)
    intro r hr
    have hh := hs r hr
    have hR := regular_first_hasDeriv L (nu N) hh.1 (Complex.slitPlane_ne_zero hr.2) hh.2.2.1
    exact ((hR.const_mul a).add ((hB upper r hr).2.1.const_mul b)).differentiableAt.differentiableWithinAt
  have he (upper : Bool) (r : ℂ) (hr : r∈halfDisk δ upper) (hl : r.re<0) :
      NegativeRadialCharts.value L N upper r=modelValue L N upper a b r ∧
      NegativeRadialCharts.first L N upper r=modelFirst L N upper a b r := by
    have hc := hcoord r ⟨mem_ball_zero_iff.mpr
      (lt_of_lt_of_le (mem_ball_zero_iff.mp hr.1) (min_le_left _ _)),hl⟩
    have hh := NegativeRadialCharts.actual_left_rows hL hN hr.2 hl
    have ho := actual_local_branch_overlap L N hr.2
    exact ⟨hh.1.trans (by simpa only [modelValue,ho.1] using hc.1),
      hh.2.trans (by simpa only [modelFirst,ho.2] using hc.2)⟩
  refine ⟨δ,hδ,a,b,hb,fun upper=>⟨hmv upper,hmf upper,?_,?_⟩⟩
  · exact analytic_eq_half_disk_of_left hδ upper
      ((NegativeRadialCharts.value_analytic L N upper).mono inter_subset_right)
      ((hmv upper).mono (fun _ hr=>half_disk_slit hr)) (fun r hr hl=>(he upper r hr hl).1)
  · exact analytic_eq_half_disk_of_left hδ upper
      ((NegativeRadialCharts.first_analytic L N upper).mono inter_subset_right)
      ((hmf upper).mono (fun _ hr=>half_disk_slit hr)) (fun r hr hl=>(he upper r hr hl).2)

end RWZ.NonASStripIncidence
