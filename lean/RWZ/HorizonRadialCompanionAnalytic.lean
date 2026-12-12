import RWZ.HorizonRadialCompanionState

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

def principalDomain : Set ℂ := ball 0 radius∩Complex.slitPlane
def liftDomain : Set ℂ := ball 0 radius∩{q : ℂ | -q∈Complex.slitPlane}

theorem principal_domain_open : IsOpen principalDomain := isOpen_ball.inter Complex.isOpen_slitPlane

theorem lift_domain_open : IsOpen liftDomain :=
  isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)

private theorem branch_analytic (L : ℝ) (s : ℂ) {logBranch : ℂ→ℂ} {q : ℂ}
    (hq : q∈ball 0 radius) (hl : AnalyticAt ℂ logBranch q) :
    AnalyticAt ℂ (value L s logBranch) q ∧ AnalyticAt ℂ (first L s logBranch) q := by
  have he : AnalyticAt ℂ (fun u : ℂ=>Complex.exp (s*logBranch u)) q := (analyticAt_const.mul hl).cexp
  exact ⟨he.mul (gauge_value_analytic L s q hq),he.mul (gauge_first_analytic L s q hq)⟩

theorem actual_principal_analytic (L : ℝ) (s : ℂ) :
    AnalyticOnNhd ℂ (value L s Complex.log) principalDomain ∧
    AnalyticOnNhd ℂ (first L s Complex.log) principalDomain := by
  exact ⟨fun _ hq=>(branch_analytic L s hq.1 (analyticAt_id.clog hq.2)).1,
    fun _ hq=>(branch_analytic L s hq.1 (analyticAt_id.clog hq.2)).2⟩

theorem actual_lift_analytic (L : ℝ) (s : ℂ) :
    (AnalyticOnNhd ℂ (value L s upperLog) liftDomain ∧
      AnalyticOnNhd ℂ (first L s upperLog) liftDomain) ∧
    (AnalyticOnNhd ℂ (value L s lowerLog) liftDomain ∧
      AnalyticOnNhd ℂ (first L s lowerLog) liftDomain) := by
  have hu (q : ℂ) (hq : q∈liftDomain) :
      AnalyticAt ℂ (value L s upperLog) q ∧ AnalyticAt ℂ (first L s upperLog) q :=
    branch_analytic L s hq.1 (((analyticAt_id.neg).clog hq.2).add analyticAt_const)
  have hl (q : ℂ) (hq : q∈liftDomain) :
      AnalyticAt ℂ (value L s lowerLog) q ∧ AnalyticAt ℂ (first L s lowerLog) q :=
    branch_analytic L s hq.1 (((analyticAt_id.neg).clog hq.2).sub analyticAt_const)
  exact ⟨⟨fun q hq=>(hu q hq).1,fun q hq=>(hu q hq).2⟩,
    ⟨fun q hq=>(hl q hq).1,fun q hq=>(hl q hq).2⟩⟩

end RWZ.HorizonRadialCompanion
