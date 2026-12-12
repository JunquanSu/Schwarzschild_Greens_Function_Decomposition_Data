import RWZ.OriginSingular

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def originSingularPrimitiveCoeff (L : ℝ) (ν : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (originSingularSlope L ν 5) 0/(n.factorial:ℂ)

/-- Actual integrated analytic remainder; no antiderivative premise. -/
noncomputable def originSingularAnalyticPrimitive (L : ℝ) (ν z : ℂ) : ℂ :=
  ∑' n : ℕ, originSingularPrimitiveCoeff L ν n*z^(n+1)/((n:ℂ)+1)

theorem origin_singular_primitive_zero (L : ℝ) (ν : ℂ) :
    originSingularAnalyticPrimitive L ν 0 = 0 := by
  simp [originSingularAnalyticPrimitive]

theorem origin_singular_primitive_hasDerivAt (L : ℝ) (ν : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasDerivAt (originSingularAnalyticPrimitive L ν) (originSingularSlope L ν 5 z) z := by
  let c := originSingularPrimitiveCoeff L ν
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt (originSingularSlope L ν 5) p 0 :=
    (origin_singular_slope_analytic L ν 5).hasFPowerSeriesAt
  obtain ⟨C,R,hC,hR,hb⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  have hcb (n : ℕ) : ‖c n‖ ≤ C*R^n := by
    simpa only [p,FormalMultilinearSeries.ofScalars_norm] using hb n
  let S := (2*R)⁻¹
  have hS : 0 < S := inv_pos.2 (by positivity)
  have hRS : R*S < 1 := by
    change R/(2*R) < 1
    apply (div_lt_one (by positivity : 0 < 2*R)).mpr
    linarith
  have hu : Summable (fun n : ℕ => (C*S)*(R*S)^n) :=
    (summable_geometric_of_lt_one (by positivity) hRS).mul_left (C*S)
  let F := fun (n : ℕ) (z : ℂ) => c n*z^(n+1)/((n:ℂ)+1)
  have hFb (n : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) S) : ‖F n z‖ ≤ (C*S)*(R*S)^n := by
    have hzS : ‖z‖ ≤ S := (mem_ball_zero_iff.mp hz).le
    have hn1 : ‖((n:ℂ)+1)‖ = (n:ℝ)+1 := by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    dsimp only [F]
    rw [norm_div,norm_mul,norm_pow,hn1]
    calc
      _ ≤ ‖c n‖*‖z‖^(n+1) := div_le_self (by positivity)
        (by linarith [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n])
      _ ≤ C*R^n*S^(n+1) := mul_le_mul (hcb n)
        (pow_le_pow_left₀ (norm_nonneg z) hzS _) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow,pow_succ]; ring
  have hFd (n : ℕ) : DifferentiableOn ℂ (F n) (ball (0:ℂ) S) := by dsimp [F]; fun_prop
  have hD := Complex.differentiableOn_tsum_of_summable_norm hu hFd isOpen_ball hFb
  have hevent := hasFPowerSeriesAt_iff.mp hp
  obtain ⟨η,hη,hηs⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨min S η,lt_min hS hη,?_⟩
  intro z hz
  have hzS : z ∈ ball (0:ℂ) S := mem_ball_zero_iff.mpr (hz.trans_le (min_le_left _ _))
  have hzη : dist z 0 < η := by rw [dist_zero_right]; exact hz.trans_le (min_le_right _ _)
  have hd := Complex.hasSum_deriv_of_summable_norm hu hFd isOpen_ball hFb hzS
  have hFn : (fun n : ℕ => deriv (F n) z) = (fun n : ℕ => c n*z^n) := by
    funext n
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : (n:ℤ)+1 ≠ 0)
    dsimp only [F]
    rw [deriv_div_const,deriv_const_mul_field,deriv_pow,Nat.add_sub_cancel]
    push_cast
    field_simp [hn]
    ring
  rw [hFn] at hd
  have hB : HasSum (fun n : ℕ => c n*z^n) (originSingularSlope L ν 5 z) := by
    simpa only [p,zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm] using hηs hzη
  have hval := hd.unique hB
  have hdiff := hD.differentiableAt (isOpen_ball.mem_nhds hzS)
  rw [←hval]
  exact hdiff.hasDerivAt

theorem origin_singular_primitive_analytic (L : ℝ) (ν : ℂ) :
    AnalyticAt ℂ (originSingularAnalyticPrimitive L ν) 0 := by
  obtain ⟨r,hr,hd⟩ := origin_singular_primitive_hasDerivAt L ν
  have hh : DifferentiableOn ℂ (originSingularAnalyticPrimitive L ν) (ball (0:ℂ) r) :=
    fun z hz => (hd z (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
  exact hh.analyticOnNhd isOpen_ball 0 (by simpa using hr)

end RWZ
