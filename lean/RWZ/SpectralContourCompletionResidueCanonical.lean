import RWZ.SpectralContourCompletionResidueLimit

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- Any two valid raw clearing orders give the SAME true coefficient.
Higher clearing is allowed; no false order-one raw-center analyticity is
assumed. A common genuine circle evaluates both actual analytic jets. -/
theorem clearing_residue_unique {f : ℂ→ℂ} {a : ℂ} {m n : ℕ}
    (hm : AnalyticAt ℂ (fun z => (z-a)^(m+1)*f z) a)
    (hn : AnalyticAt ℂ (fun z => (z-a)^(n+1)*f z) a) :
    iteratedDeriv m (fun z => (z-a)^(m+1)*f z) a/(m.factorial:ℂ)=
      iteratedDeriv n (fun z => (z-a)^(n+1)*f z) a/(n.factorial:ℂ) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hm.eventually_analyticAt.and hn.eventually_analyticAt)
  let ρ := r/2
  have hρ : 0<ρ := half_pos hr
  have hm' : AnalyticOnNhd ℂ (fun z => (z-a)^(m+1)*f z) (closedBall a ρ) :=
    fun z hz => (hball (closedBall_subset_ball (half_lt_self hr) hz)).1
  have hn' : AnalyticOnNhd ℂ (fun z => (z-a)^(n+1)*f z) (closedBall a ρ) :=
    fun z hz => (hball (closedBall_subset_ball (half_lt_self hr) hz)).2
  have hcircle (j : ℕ) : (∮z in C(a,ρ),((z-a)^(j+1)*f z)/(z-a)^(j+1))=
      (∮z in C(a,ρ),f z) := by
    apply circleIntegral.integral_congr hρ.le
    intro z hz
    have hza : z-a≠0 := by
      intro he
      have he' : z=a := sub_eq_zero.mp he
      rw [he'] at hz
      have hh := mem_sphere.mp hz
      simp only [dist_self] at hh
      linarith
    field_simp
  have hM := SpectralContourPole.local_high_cauchy hρ hm' m
  have hN := SpectralContourPole.local_high_cauchy hρ hn' n
  rw [hcircle] at hM hN
  have hp : (2*Real.pi*I:ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  exact mul_left_cancel₀ hp (hM.symm.trans hN)

/-- The actual weighted residue is independent of the automatic finite
plan and the clearing witness. This supplies the stable finite prefix
and the later high-QNM source-residue dictionary. -/
theorem actual_ordinary_coefficient_plan_independent {ell : ℕ} {hell : 2≤ell}
    {c d σ : ℝ} (P : ContourPlan ell hell c) (P' : ContourPlan ell hell d)
    (p : Parity) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ}
    (ha : a∈P.F) (ha' : a∈P'.F) (hs : 0<σ*a.re) :
    ordinaryCoefficient P p σ hσ T X Y a=ordinaryCoefficient P' p σ hσ T X Y a := by
  exact clearing_residue_unique (actual_ordinary_order_spec P p hσ T X Y ha hs).1
    (actual_ordinary_order_spec P' p hσ T X Y ha' hs).1

end RWZ.SpectralContourCompletion
