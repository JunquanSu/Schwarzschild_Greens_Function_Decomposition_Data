import RWZ.OriginFrobeniusSeries
import RWZ.PhysicalFrobeniusODE

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem origin_euler_derivative (L : ℝ) (ν : ℂ) (k : ℕ) (ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    ρ*deriv (originEulerSum L ν k) ρ = originEulerSum L ν (k+1) ρ := by
  let K := originCoefficientScale L ν
  have hK : 0 < K := by linarith [origin_coefficient_scale_ge_one L ν]
  have hzi : ‖ρ‖ < K⁻¹ := by
    apply (mul_lt_mul_left hK).mp
    simpa only [mul_inv_cancel₀ hK.ne'] using hρ
  obtain ⟨r,hρr,hrK⟩ := exists_between hzi
  have hr : 0 < r := (norm_nonneg ρ).trans_lt hρr
  have hKr : K*r < 1 := by
    have h := mul_lt_mul_of_pos_left hrK hK
    simpa only [mul_inv_cancel₀ hK.ne'] using h
  have hg := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖K*r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (mul_pos hK hr)])
  have hd := Complex.hasSum_deriv_of_summable_norm hg
    (F := fun (n : ℕ) (z : ℂ) => (n:ℂ)^k*originRegularCoeff L ν n*z^n)
    (fun n => by fun_prop) isOpen_ball
    (fun n z hz => by
      have hz' : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
      simp only [norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _ ≤ (n:ℝ)^k*K^n*r^n := mul_le_mul
          (mul_le_mul_of_nonneg_left (origin_regular_coeff_bound L ν n) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg z) hz' n) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow]; ring)
    (show ρ ∈ ball (0:ℂ) r by simpa using hρr)
  have ht := hd.mul_left ρ
  have he : (fun n : ℕ => ρ*deriv (fun z : ℂ => (n:ℂ)^k*originRegularCoeff L ν n*z^n) ρ) =
      (fun n : ℕ => (n:ℂ)^(k+1)*originRegularCoeff L ν n*ρ^n) := by
    funext n
    rw [deriv_const_mul_field,deriv_pow,pow_succ]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel,pow_succ]; ring
  rw [he] at ht
  exact ht.tsum_eq.symm

theorem origin_euler_differentiable (L : ℝ) (ν : ℂ) (k : ℕ) (ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) : DifferentiableAt ℂ (originEulerSum L ν k) ρ := by
  let K := originCoefficientScale L ν
  have hK : 0 < K := by linarith [origin_coefficient_scale_ge_one L ν]
  have hzi : ‖ρ‖ < K⁻¹ := by
    apply (mul_lt_mul_left hK).mp
    simpa only [mul_inv_cancel₀ hK.ne'] using hρ
  obtain ⟨r,hρr,hrK⟩ := exists_between hzi
  have hr : 0 < r := (norm_nonneg ρ).trans_lt hρr
  have hKr : K*r < 1 := by
    have h := mul_lt_mul_of_pos_left hrK hK
    simpa only [mul_inv_cancel₀ hK.ne'] using h
  have hg := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖K*r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (mul_pos hK hr)])
  refine DifferentiableOn.differentiableAt (s := ball (0:ℂ) r) ?_
    (isOpen_ball.mem_nhds (by simpa using hρr))
  apply Complex.differentiableOn_tsum_of_summable_norm hg
    (F := fun (n : ℕ) (z : ℂ) => (n:ℂ)^k*originRegularCoeff L ν n*z^n)
    (fun n => by fun_prop) isOpen_ball
  intro n z hz
  have hz' : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (n:ℝ)^k*K^n*r^n := mul_le_mul
      (mul_le_mul_of_nonneg_left (origin_regular_coeff_bound L ν n) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg z) hz' n) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end RWZ
