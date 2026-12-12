import RWZ.QNMFirstCorrectionBanks
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

theorem first_incidence_model_analytic (ell : ℕ) (R : ℝ) (s : ℂ) :
    AnalyticAt ℂ (firstIncidenceModel ell R) s := by
  unfold firstIncidenceModel horizonPeriodLeadingMu
  simp_rw [←Complex.exp_neg]
  fun_prop

theorem first_minus_model_analytic (ell : ℕ) (R : ℝ) (s : ℂ) :
    AnalyticAt ℂ (firstMinusIncidenceModel ell R) s := by
  unfold firstMinusIncidenceModel horizonPeriodLeadingMu
  fun_prop

theorem inner_unit_disk_contained {a R : ℝ} {z : ℂ} (hz : ‖z+(R:ℂ)‖≤a) :
    closedBall z 1⊆closedBall (-(R:ℂ)) (a+1) := by
  intro w hw
  have hwz : ‖w-z‖≤1 := by simpa only [mem_closedBall,dist_eq_norm] using hw
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
  have he : w+(R:ℂ)=(w-z)+(z+(R:ℂ)) := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hwz hz).trans_eq (by ring))

/-- Derivative of the actual analytic FIRST-CORRECTION ERROR, with R
and the larger-family width a+1 FIXED. Not differentiation of pointwise O,
and not a derivative of a raw lattice assignment. -/
theorem actual_incidence_error_cauchy (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀z : ℂ,‖z+(R:ℂ)‖≤a →
      ‖deriv (fun s=>PhysicalIncidenceProjector.hatA .axial ell hell (a+1) R 1 s-
        firstIncidenceModel ell R s) z‖≤C/R := by
  have ha1 : 0<a+1 := by linarith
  obtain ⟨Rs,C,hRs,hC,hb⟩ := actual_incidence_first ell hell ha1
  refine ⟨max Rs (PhysicalIncidenceProjector.threshold .axial ell (a+1)),C,
    hRs.trans_le (le_max_left _ _),hC,?_⟩
  intro R hR z hz
  have hsub := inner_unit_disk_contained hz
  have he : AnalyticOnNhd ℂ (fun s=>PhysicalIncidenceProjector.hatA .axial ell hell (a+1) R 1 s-
      firstIncidenceModel ell R s) (closedBall (-(R:ℂ)) (a+1)) := by
    intro s hs
    exact (PhysicalIncidenceProjector.hatA_analytic_disk .axial ell hell ha1
      ((le_max_right _ _).trans hR) (Or.inl rfl) s hs).sub (first_incidence_model_analytic ell R s)
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (he.differentiableOn.diffContOnCl_ball hsub) (fun w hw=>by
      have hws : ‖w+(R:ℂ)‖≤a+1 := by
        simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hsub (sphere_subset_closedBall hw)
      exact hb R ((le_max_left _ _).trans hR) w hws)
  simpa only [div_one] using hd

theorem actual_minus_error_cauchy (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀z : ℂ,‖z+(R:ℂ)‖≤a →
      ‖deriv (fun s=>PhysicalIncidenceProjector.bankHatA .axial ell hell (a+1) R (-1) s-
        firstMinusIncidenceModel ell R s) z‖≤C/R := by
  have ha1 : 0<a+1 := by linarith
  obtain ⟨Rs,C,hRs,hC,hb⟩ := actual_minus_incidence_first ell hell ha1
  refine ⟨max Rs (PhysicalIncidenceProjector.threshold .axial ell (a+1)),C,
    hRs.trans_le (le_max_left _ _),hC,?_⟩
  intro R hR z hz
  have hsub := inner_unit_disk_contained hz
  have he : AnalyticOnNhd ℂ (fun s=>PhysicalIncidenceProjector.bankHatA .axial ell hell (a+1) R (-1) s-
      firstMinusIncidenceModel ell R s) (closedBall (-(R:ℂ)) (a+1)) := by
    intro s hs
    exact (PhysicalIncidenceProjector.bankHatA_analytic_disk .axial ell hell ha1
      ((le_max_right _ _).trans hR) (Or.inr rfl) s hs).sub (first_minus_model_analytic ell R s)
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (he.differentiableOn.diffContOnCl_ball hsub) (fun w hw=>by
      have hws : ‖w+(R:ℂ)‖≤a+1 := by
        simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hsub (sphere_subset_closedBall hw)
      exact hb R ((le_max_left _ _).trans hR) w hws)
  simpa only [div_one] using hd

end RWZ.QNMFirstCorrection
