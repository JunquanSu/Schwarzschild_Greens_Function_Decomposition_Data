import RWZ.PhysicalFrobeniusMeromorphic

namespace RWZ
open Complex Finset Filter PowerSeries Metric
open scoped Topology
set_option maxHeartbeats 800000

noncomputable def physicalFrobeniusEulerSum (w : ℕ → ℂ) (s : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' (m : ℕ), (m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m

private theorem weighted_series_summable (b : ℕ → ℂ) {P R : ℝ}
    (hP : 0 ≤ P) (hR : 0 < R) (hb : ∀ m, ‖b m‖ ≤ P*R^m)
    (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) :
    Summable (fun m : ℕ => ‖(m:ℂ)^k*b m*z^m‖) := by
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
  intro m
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb m) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Classical Euler derivative of the convergent series, obtained by
Weierstrass differentiation under a proved summable majorant. -/
theorem physical_frobenius_euler_derivative (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) :
    z*deriv (physicalFrobeniusEulerSum w s k) z = physicalFrobeniusEulerSum w s (k+1) z := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound w s hC hR hw
  have hzi : ‖z‖ < R⁻¹ := by
    apply (mul_lt_mul_left hR).mp
    simpa [mul_inv_cancel₀ hR.ne'] using hz
  obtain ⟨r,hzr,hrR⟩ := exists_between hzi
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hrr : R*r < 1 := by
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left hrR hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (mul_pos hR hr)])).mul_left P
  have hd := Complex.hasSum_deriv_of_summable_norm hg
    (F := fun (m : ℕ) (y : ℂ) => (m:ℂ)^k*physicalFrobeniusCoeff w s m*y^m)
    (fun m => by fun_prop) isOpen_ball
    (fun m y hy => by
      have hy' : ‖y‖ ≤ r := (mem_ball_zero_iff.mp hy).le
      simp only [norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*r^m := mul_le_mul
          (mul_le_mul_of_nonneg_left (hb m) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg y) hy' m) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow]; ring)
    (show z ∈ ball (0:ℂ) r by simpa using hzr)
  have ht := hd.mul_left z
  have he : (fun m : ℕ => z*deriv (fun y : ℂ => (m:ℂ)^k*physicalFrobeniusCoeff w s m*y^m) z) =
      (fun m : ℕ => (m:ℂ)^(k+1)*physicalFrobeniusCoeff w s m*z^m) := by
    ext m
    rw [deriv_const_mul_field,deriv_pow,pow_succ]
    cases m with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel,pow_succ]; ring
  rw [he] at ht
  exact ht.tsum_eq.symm

theorem physical_frobenius_classical_system (w : ℕ → ℂ) (s : ℂ) (hw0 : w 0 = 0)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    z*deriv (physicalFrobeniusEulerSum w s 0) z = physicalFrobeniusEulerSum w s 1 z ∧
    z*deriv (physicalFrobeniusEulerSum w s 1) z+2*s*physicalFrobeniusEulerSum w s 1 z =
      (∑' j, w j*z^j)*physicalFrobeniusSum w s z := by
  refine ⟨physical_frobenius_euler_derivative w s hC hR hw 0 hz,?_⟩
  rw [physical_frobenius_euler_derivative w s hC hR hw 1 hz]
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound w s hC hR hw
  have hwz := weighted_series_summable w hC.le hR hw 0 hz
  simp only [pow_zero,one_mul] at hwz
  have hbz := physical_frobenius_local_summable w s hC hR hw hz
  rw [physicalFrobeniusSum,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hwz hbz]
  have he (m : ℕ) :
      ((m:ℂ)^2*physicalFrobeniusCoeff w s m*z^m)+
        2*s*((m:ℂ)^1*physicalFrobeniusCoeff w s m*z^m) =
      ∑ p ∈ antidiagonal m, (w p.1*z^p.1)*(physicalFrobeniusCoeff w s p.2*z^p.2) := by
    have hformal := congrArg (coeff ℂ m) (physical_frobenius_formal_solution w s hw0 hs)
    rw [physicalFrobeniusOperator,map_sub,map_add,coeff_C_mul,
      physical_euler_coeff,physical_euler_coeff,coeff_mul] at hformal
    simp only [physicalFrobeniusSeries,coeff_mk,map_zero] at hformal
    have hsum : (∑ p ∈ antidiagonal m, w p.1*physicalFrobeniusCoeff w s p.2)*z^m =
        ∑ p ∈ antidiagonal m, (w p.1*z^p.1)*(physicalFrobeniusCoeff w s p.2*z^p.2) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [←mem_antidiagonal.mp hp,pow_add]
      ring
    rw [←hsum]
    linear_combination hformal*z^m
  have h2 := (weighted_series_summable _ hP.le hR hb 2 hz).of_norm
  have h1 := ((weighted_series_summable _ hP.le hR hb 1 hz).of_norm).mul_left (2*s)
  rw [physicalFrobeniusEulerSum,physicalFrobeniusEulerSum,←tsum_mul_left,←h2.tsum_add h1]
  apply tsum_congr
  exact he

theorem physical_frobenius_euler_differentiable (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) :
    DifferentiableAt ℂ (physicalFrobeniusEulerSum w s k) z := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound w s hC hR hw
  have hzi : ‖z‖ < R⁻¹ := by
    apply (mul_lt_mul_left hR).mp
    simpa [mul_inv_cancel₀ hR.ne'] using hz
  obtain ⟨r,hzr,hrR⟩ := exists_between hzi
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hrr : R*r < 1 := by
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left hrR hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos (mul_pos hR hr)])).mul_left P
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (F := fun (m : ℕ) (y : ℂ) => (m:ℂ)^k*physicalFrobeniusCoeff w s m*y^m)
    (fun m => by fun_prop) isOpen_ball
    (fun m y hy => by
      have hy' : ‖y‖ ≤ r := (mem_ball_zero_iff.mp hy).le
      simp only [norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*r^m := mul_le_mul
          (mul_le_mul_of_nonneg_left (hb m) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg y) hy' m) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow]; ring)
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by simpa using hzr))

theorem physical_frobenius_unit_state (w : ℕ → ℂ) (s : ℂ) :
    physicalFrobeniusEulerSum w s 0 0 = 1 ∧ physicalFrobeniusEulerSum w s 1 0 = 0 := by
  constructor
  · rw [physicalFrobeniusEulerSum,tsum_eq_single 0]
    · simp [physical_frobenius_unit]
    · intro m hm
      simp [zero_pow hm]
  · rw [physicalFrobeniusEulerSum,tsum_eq_single 0]
    · simp
    · intro m hm
      simp [zero_pow hm]

theorem physical_rw_classical_system (L : ℝ) (s : ℂ)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      z*deriv (physicalFrobeniusEulerSum (physicalRWCoeff L) s 0) z =
        physicalFrobeniusEulerSum (physicalRWCoeff L) s 1 z ∧
      z*deriv (physicalFrobeniusEulerSum (physicalRWCoeff L) s 1) z+
        2*s*physicalFrobeniusEulerSum (physicalRWCoeff L) s 1 z =
        physicalComplexRW L z*physicalFrobeniusSum (physicalRWCoeff L) s z := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  refine ⟨min 1 R⁻¹,lt_min (by norm_num) (inv_pos.mpr hR),?_⟩
  intro z hz
  have hrz : R*‖z‖ < 1 := by
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left (lt_of_lt_of_le hz (min_le_right _ _)) hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have h := physical_frobenius_classical_system _ s (physical_rw_coeff_zero L) hs hC hR hb hrz
  rw [(physical_rw_taylor L (lt_of_lt_of_le hz (min_le_left _ _))).tsum_eq] at h
  exact h

theorem physical_zerilli_classical_system {lam : ℝ} (hlam : 0 < lam) (s : ℂ)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      z*deriv (physicalFrobeniusEulerSum (physicalZerilliCoeff lam) s 0) z =
        physicalFrobeniusEulerSum (physicalZerilliCoeff lam) s 1 z ∧
      z*deriv (physicalFrobeniusEulerSum (physicalZerilliCoeff lam) s 1) z+
        2*s*physicalFrobeniusEulerSum (physicalZerilliCoeff lam) s 1 z =
        physicalComplexZerilli lam z*physicalFrobeniusSum (physicalZerilliCoeff lam) s z := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam 0 (by simp))
  refine ⟨min 1 R⁻¹,lt_min (by norm_num) (inv_pos.mpr hR),?_⟩
  intro z hz
  have hrz : R*‖z‖ < 1 := by
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left (lt_of_lt_of_le hz (min_le_right _ _)) hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have h := physical_frobenius_classical_system _ s (physical_zerilli_coeff_zero lam) hs hC hR hb hrz
  rw [(physical_zerilli_taylor hlam (lt_of_lt_of_le hz (min_le_left _ _))).tsum_eq] at h
  exact h

end RWZ
