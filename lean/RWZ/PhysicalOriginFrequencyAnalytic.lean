import RWZ.PhysicalOriginFrequency

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual coefficient-defined Euler sums are holomorphic on a whole
enlarged frequency disk by a derived uniform geometric majorant. -/
theorem physical_origin_frequency_euler_open (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1) (k : ℕ) :
    AnalyticOnNhd ℂ (fun ζ => originEulerSum L ζ k ρ) (ball ν0 (A+1)) := by
  let M := physicalOriginFrequencyScale L ν0 A
  have hM : 0 ≤ M := by linarith [physical_origin_frequency_scale_ge_one L ν0 A]
  have hu := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖M*‖ρ‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])
  let F := fun (n : ℕ) (ζ : ℂ) => (n:ℂ)^k*originRegularCoeff L ζ n*ρ^n
  have hFd (n : ℕ) : DifferentiableOn ℂ (F n) (ball ν0 (A+1)) := by
    intro ζ _
    exact ((analyticAt_const.mul (physical_origin_frequency_coefficient_entire L n ζ)).mul
      analyticAt_const).differentiableAt.differentiableWithinAt
  have hFb (n : ℕ) (ζ : ℂ) (hζ : ζ ∈ ball ν0 (A+1)) : ‖F n ζ‖ ≤ (n:ℝ)^k*(M*‖ρ‖)^n := by
    dsimp only [F]
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
    calc
      _ ≤ (n:ℝ)^k*M^n*‖ρ‖^n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (physical_origin_frequency_coefficient_bound L ν0 ζ A hA (mem_closedBall.mpr hζ.le) n)
          (by positivity)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu hFd isOpen_ball hFb
  exact hd.analyticOnNhd isOpen_ball

theorem physical_origin_frequency_euler (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1) (k : ℕ) :
    AnalyticOnNhd ℂ (fun ζ => originEulerSum L ζ k ρ) (closedBall ν0 A) :=
  (physical_origin_frequency_euler_open L ν0 ρ A hA hρ k).mono
    (closedBall_subset_ball (by linarith))

theorem physical_origin_frequency_regular (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1) :
    AnalyticOnNhd ℂ (fun ζ => originRegularPhysical L ζ ρ) (closedBall ν0 A) := by
  intro ζ hζ
  have hg := physical_origin_frequency_euler L ν0 ρ A hA hρ 0 ζ hζ
  simp only [origin_euler_zero] at hg
  exact analyticAt_const.mul hg

theorem physical_origin_frequency_xstate (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1) (h0 : ρ ≠ 0) :
    AnalyticOnNhd ℂ (fun ζ => originRegularXState L ζ ρ) (closedBall ν0 A) := by
  intro ζ hζ
  have hg := physical_origin_frequency_euler L ν0 ρ A hA hρ 0 ζ hζ
  have hE := physical_origin_frequency_euler L ν0 ρ A hA hρ 1 ζ hζ
  simp only [origin_euler_zero] at hg
  let f := fun η : ℂ => ρ*(ρ-1)*(3*originRegularSum L η ρ+originEulerSum L η 1 ρ)
  have hf : AnalyticAt ℂ f ζ := analyticAt_const.mul ((analyticAt_const.mul hg).add hE)
  have he : (fun η => originRegularXState L η ρ) =ᶠ[𝓝 ζ] f := by
    have hζopen : ζ ∈ ball ν0 (A+1) := closedBall_subset_ball (by linarith) hζ
    filter_upwards [isOpen_ball.eventually_mem hζopen] with η hη
    have hK := physical_origin_frequency_scale_bound L ν0 η A hA (ball_subset_closedBall hη)
    have hc : originCoefficientScale L η*‖ρ‖ < 1 :=
      (mul_le_mul_of_nonneg_right hK (norm_nonneg ρ)).trans_lt hρ
    rw [origin_regular_xstate_identity L η ρ hc h0]
    dsimp only [f]
    rw [origin_euler_first L η ρ hc]
    ring
  exact (analyticAt_congr he).mpr hf

end RWZ
