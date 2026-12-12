import RWZ.PhysicalFrobeniusODE
import RWZ.PhysicalFrobeniusResidue

namespace RWZ.HorizonObstructionLeaver
open PowerSeries Finset Complex

/-- A zero actual finite obstruction supplies the resonant equation rather
than assuming false nonresonance at the lattice point. -/
theorem resonant_formal_solution (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0=0) (hnum : physicalFrobeniusNumerator w N (-(N:ℂ)/2)=0) :
    physicalFrobeniusOperator w (-(N:ℂ)/2) (physicalFrobeniusSeries w (-(N:ℂ)/2))=0 := by
  ext m
  cases m with
  | zero =>
    simp [physicalFrobeniusOperator,physical_euler_coeff,coeff_zero_eq_constantCoeff,
      physicalFrobeniusSeries,hw0,physicalEuler]
  | succ n =>
    rw [physical_operator_coeff w _ _ hw0
      (by simp [physicalFrobeniusSeries,physical_frobenius_unit]) (by omega)]
    simp only [physicalFrobeniusSeries,coeff_mk,map_zero]
    by_cases he : n+1=N
    · rw [he]
      have hzero : (N:ℂ)+2*(-(N:ℂ)/2)=0 := by ring
      rw [hzero,mul_zero,zero_mul]
      simpa only [zero_sub,physicalFrobeniusNumerator] using neg_eq_zero.mpr hnum
    · have hs : ((n+1:ℕ):ℂ)+2*(-(N:ℂ)/2)≠0 := by
        intro h
        apply he
        have hn : ((n+1:ℕ):ℂ)=(N:ℂ) := by linear_combination h
        exact_mod_cast hn
      rw [physical_frobenius_recurrence w _ (by omega) hs,sub_self]

theorem zero_residue_numerator (w : ℕ → ℂ) (N : ℕ) (hN : 0<N)
    (hz : physicalFrobeniusResidue w N=0) : physicalFrobeniusNumerator w N (-(N:ℂ)/2)=0 := by
  have hd : 2*(N:ℂ)≠0 := mul_ne_zero (by norm_num) (by exact_mod_cast hN.ne')
  have h := congrArg (fun z : ℂ => z*(2*(N:ℂ))) hz
  dsimp only at h
  unfold physicalFrobeniusResidue horizonObstruction at h
  rw [div_mul_cancel₀ _ hd,zero_mul] at h
  exact h

private theorem local_weighted_summable (b : ℕ → ℂ) {P R : ℝ}
    (hR : 0 < R) (hb : ∀ m, ‖b m‖ ≤ P*R^m)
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

theorem classical_system_of_formal (w : ℕ → ℂ) (s : ℂ)
    (hformal : physicalFrobeniusOperator w s (physicalFrobeniusSeries w s)=0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    z*deriv (physicalFrobeniusEulerSum w s 0) z = physicalFrobeniusEulerSum w s 1 z ∧
    z*deriv (physicalFrobeniusEulerSum w s 1) z+2*s*physicalFrobeniusEulerSum w s 1 z =
      (∑' j, w j*z^j)*physicalFrobeniusSum w s z := by
  refine ⟨physical_frobenius_euler_derivative w s hC hR hw 0 hz,?_⟩
  rw [physical_frobenius_euler_derivative w s hC hR hw 1 hz]
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound w s hC hR hw
  have hwz := local_weighted_summable w hR hw 0 hz
  simp only [pow_zero,one_mul] at hwz
  have hbz := physical_frobenius_local_summable w s hC hR hw hz
  rw [physicalFrobeniusSum,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hwz hbz]
  have he (m : ℕ) :
      ((m:ℂ)^2*physicalFrobeniusCoeff w s m*z^m)+
        2*s*((m:ℂ)^1*physicalFrobeniusCoeff w s m*z^m) =
      ∑ p ∈ antidiagonal m, (w p.1*z^p.1)*(physicalFrobeniusCoeff w s p.2*z^p.2) := by
    have hformal := congrArg (coeff ℂ m) hformal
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
  have h2 := (local_weighted_summable _ hR hb 2 hz).of_norm
  have h1 := ((local_weighted_summable _ hR hb 1 hz).of_norm).mul_left (2*s)
  rw [physicalFrobeniusEulerSum,physicalFrobeniusEulerSum,←tsum_mul_left,←h2.tsum_add h1]
  apply tsum_congr
  exact he

/-- Actual physical RW Euler system at a resonant zero-obstruction point.
All coefficient analyticity/growth/source assumptions are discharged by
the frozen actual Lambert potential. -/
theorem actual_RW_zero_residue_system (L : ℝ) (N : ℕ) (hN : 0<N)
    (hzero : physicalFrobeniusResidue (physicalRWCoeff L) N=0) :
    ∃ r : ℝ,0<r ∧ ∀ z : ℂ,‖z‖<r →
      z*deriv (physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 0) z=
        physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 1 z ∧
      z*deriv (physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 1) z-
        (N:ℂ)*physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 1 z=
        physicalComplexRW L z*physicalFrobeniusSum (physicalRWCoeff L) (-(N:ℂ)/2) z := by
  have hn := zero_residue_numerator (physicalRWCoeff L) N hN hzero
  have hf := resonant_formal_solution (physicalRWCoeff L) N (physical_rw_coeff_zero L) hn
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  refine ⟨min 1 R⁻¹,lt_min (by norm_num) (inv_pos.mpr hR),?_⟩
  intro z hz
  have hrz : R*‖z‖<1 := by
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left (lt_of_lt_of_le hz (min_le_right _ _)) hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have h := classical_system_of_formal (physicalRWCoeff L) (-(N:ℂ)/2) hf hC hR hb hrz
  rw [(physical_rw_taylor L (lt_of_lt_of_le hz (min_le_left _ _))).tsum_eq] at h
  refine ⟨h.1,?_⟩
  convert h.2 using 1
  ring

end RWZ.HorizonObstructionLeaver
