import RWZ.PhysicalOriginFrequencyCauchy

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

private theorem primitive_term_bound (c z : ℂ) (r S : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (_hS : 0 ≤ S) (hc : ‖c‖ ≤ 8*r⁻¹^(n+5)) (hz : ‖z‖ ≤ S) :
    ‖c*z^(n+1)/((n:ℂ)+1)‖ ≤ (8*r⁻¹^5*S)*(r⁻¹*S)^n := by
  have hn1 : ‖((n:ℂ)+1)‖ = (n:ℝ)+1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [norm_div,norm_mul,norm_pow,hn1]
  calc
    _ ≤ ‖c‖*‖z‖^(n+1) := div_le_self (by positivity)
      (by linarith [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n])
    _ ≤ (8*r⁻¹^(n+5))*S^(n+1) := mul_le_mul hc
      (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity) (by positivity)
    _ = _ := by rw [pow_add,pow_succ,mul_pow]; ring

theorem physical_origin_frequency_primitive_analytic (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) :
    AnalyticOnNhd ℂ (fun ζ => originSingularAnalyticPrimitive L ζ ρ) (closedBall ν0 A) := by
  let r := physicalOriginFrequencyRadius L ν0 A
  have hr : 0 < r := physical_origin_frequency_radius_pos L ν0 A
  have hq : r⁻¹*‖ρ‖ < 1 := by
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_lt_one hr).mpr hρ
  have hu := (summable_geometric_of_lt_one (by positivity : 0 ≤ r⁻¹*‖ρ‖) hq).mul_left
    (8*r⁻¹^5*‖ρ‖)
  let F := fun (n : ℕ) (ζ : ℂ) => originSingularPrimitiveCoeff L ζ n*ρ^(n+1)/((n:ℂ)+1)
  have hFd (n : ℕ) : DifferentiableOn ℂ (F n) (ball ν0 (A+1)) := by
    intro ζ _
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : (n:ℤ)+1≠0)
    exact ((physical_origin_frequency_primitive_coefficient_entire L n ζ).mul
      analyticAt_const).div analyticAt_const hn |>.differentiableAt.differentiableWithinAt
  have hFb (n : ℕ) (ζ : ℂ) (hζ : ζ ∈ ball ν0 (A+1)) :
      ‖F n ζ‖ ≤ (8*r⁻¹^5*‖ρ‖)*(r⁻¹*‖ρ‖)^n := by
    exact primitive_term_bound _ _ r ‖ρ‖ n hr.le (norm_nonneg _)
      (physical_origin_frequency_primitive_coefficient_bound L ν0 ζ A hA
        (ball_subset_closedBall hζ) n) le_rfl
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu hFd isOpen_ball hFb
  exact (hd.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by linarith))

theorem physical_origin_frequency_primitive_spatial (L : ℝ) (ν0 ζ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1)) :
    AnalyticOnNhd ℂ (originSingularAnalyticPrimitive L ζ)
      (ball 0 (physicalOriginFrequencyRadius L ν0 A)) := by
  let r := physicalOriginFrequencyRadius L ν0 A
  have hr : 0 < r := physical_origin_frequency_radius_pos L ν0 A
  intro z hz
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  obtain ⟨S,hzS,hSr⟩ := exists_between hzr
  have hS : 0 < S := (norm_nonneg z).trans_lt hzS
  have hq : r⁻¹*S < 1 := by
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_lt_one hr).mpr hSr
  have hu := (summable_geometric_of_lt_one (by positivity : 0 ≤ r⁻¹*S) hq).mul_left (8*r⁻¹^5*S)
  let F := fun (n : ℕ) (w : ℂ) => originSingularPrimitiveCoeff L ζ n*w^(n+1)/((n:ℂ)+1)
  have hFd (n : ℕ) : DifferentiableOn ℂ (F n) (ball (0:ℂ) S) := by dsimp [F]; fun_prop
  have hFb (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) S) :
      ‖F n w‖ ≤ (8*r⁻¹^5*S)*(r⁻¹*S)^n :=
    primitive_term_bound _ _ r S n hr.le hS.le
      (physical_origin_frequency_primitive_coefficient_bound L ν0 ζ A hA hζ n)
      (mem_ball_zero_iff.mp hw).le
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu hFd isOpen_ball hFb
  exact hd.analyticOnNhd isOpen_ball z (mem_ball_zero_iff.mpr hzS)

theorem physical_origin_frequency_slopes_spatial (L : ℝ) (ν0 ζ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1)) (n : ℕ) :
    AnalyticOnNhd ℂ (originSingularSlope L ζ n)
      (ball 0 (physicalOriginFrequencyRadius L ν0 A)) := by
  induction n with
  | zero =>
    intro ρ hρ
    exact physical_origin_frequency_factor_spatial L ν0 ζ ρ A hA hζ
      (physical_origin_frequency_radius_small L ν0 ρ A (mem_ball_zero_iff.mp hρ).le)
  | succ n ih =>
    have hd := (Complex.differentiableOn_dslope
      (ball_mem_nhds (0:ℂ) (physical_origin_frequency_radius_pos L ν0 A))).2 ih.differentiableOn
    exact hd.analyticOnNhd isOpen_ball

/-- The original actual primitive derivative holds throughout the COMMON
radial disk, by its proved analytic continuation; no desired derivative
or uniform neighborhood is passed as a premise. -/
theorem physical_origin_frequency_primitive_derivative (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) :
    HasDerivAt (originSingularAnalyticPrimitive L ζ) (originSingularSlope L ζ 5 ρ) ρ := by
  have hP := physical_origin_frequency_primitive_spatial L ν0 ζ A hA hζ
  have hB := physical_origin_frequency_slopes_spatial L ν0 ζ A hA hζ 5
  have hD : AnalyticOnNhd ℂ (deriv (originSingularAnalyticPrimitive L ζ))
      (ball 0 (physicalOriginFrequencyRadius L ν0 A)) := fun z hz => (hP z hz).deriv
  have he : deriv (originSingularAnalyticPrimitive L ζ) =ᶠ[𝓝 0] originSingularSlope L ζ 5 := by
    obtain ⟨r,hr,hd⟩ := origin_singular_primitive_hasDerivAt L ζ
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    exact (hd z (mem_ball_zero_iff.mp hz)).deriv
  have hh := hD.eqOn_of_preconnected_of_eventuallyEq hB (convex_ball (0:ℂ) _).isPreconnected
    (mem_ball_self (physical_origin_frequency_radius_pos L ν0 A)) he
    (mem_ball_zero_iff.mpr hρ)
  rw [←hh]
  exact (hP ρ (mem_ball_zero_iff.mpr hρ)).differentiableAt.hasDerivAt

theorem physical_origin_frequency_singular (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) :
    AnalyticOnNhd ℂ (fun ζ => originSingularPhysical L ζ ρ) (closedBall ν0 A) := by
  have hc := physical_origin_frequency_radius_small L ν0 ρ A hρ.le
  intro ζ hζ
  have hF := physical_origin_frequency_regular L ν0 ρ A hA (by linarith) ζ hζ
  have hP := physical_origin_frequency_primitive_analytic L ν0 ρ A hA hρ ζ hζ
  have h1 := physical_origin_frequency_singular_coefficient_entire L 1 ζ
  have h2 := physical_origin_frequency_singular_coefficient_entire L 2 ζ
  have h3 := physical_origin_frequency_singular_coefficient_entire L 3 ζ
  have h4 := physical_origin_frequency_singular_coefficient_entire L 4 ζ
  have hJ : AnalyticAt ℂ (fun ξ => originSingularReduction L ξ ρ) ζ := by
    unfold originSingularReduction
    exact (((((analyticAt_const.sub
      ((h1.mul analyticAt_const).div analyticAt_const (by norm_num))).sub
      ((h2.mul analyticAt_const).div analyticAt_const (by norm_num))).sub
      (h3.mul analyticAt_const)).add (h4.mul analyticAt_const)).add hP)
  exact analyticAt_const.mul (hF.mul hJ)

end RWZ
