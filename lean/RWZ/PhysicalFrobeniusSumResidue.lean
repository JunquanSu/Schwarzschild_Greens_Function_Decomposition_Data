import RWZ.PhysicalFrobeniusUniform

namespace RWZ
open Complex Finset Filter PowerSeries
open scoped Topology

/-- Evaluation of the reflected residue series, with convergence proved
from the actual recurrence majorant. -/
theorem physical_reflected_residue_sum (w : ℕ → ℂ) (N : ℕ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    (∑' m, coeff ℂ m (physicalReflectedResidueSeries w N)*z^m) =
      physicalFrobeniusResidue w N*z^N*physicalFrobeniusSum w ((N:ℂ)/2) z := by
  let f := fun m => coeff ℂ m (physicalReflectedResidueSeries w N)*z^m
  have hpos := (physical_frobenius_local_summable w ((N:ℂ)/2) hC hR hw hz).of_norm.hasSum
  have hshift : HasSum (fun n => f (n+N))
      (physicalFrobeniusResidue w N*z^N*physicalFrobeniusSum w ((N:ℂ)/2) z) := by
    convert hpos.mul_left (physicalFrobeniusResidue w N*z^N) using 1
    ext n
    simp only [f,physical_reflected_residue_coeff,show N ≤ n+N by omega,ite_true,
      Nat.add_sub_cancel,pow_add]
    ring
  have hzero : ∑ m ∈ range N, f m = 0 := by
    apply sum_eq_zero
    intro m hm
    change coeff ℂ m (physicalReflectedResidueSeries w N)*z^m = 0
    rw [physical_reflected_residue_prefix w N m (mem_range.mp hm),zero_mul]
  have hall := (hasSum_nat_add_iff N).mp hshift
  simpa only [hzero,add_zero] using hall.tsum_eq

/-- Full local series residue factorization. Unlike the coefficient theorem,
this statement includes a justified interchange with the infinite series. -/
theorem physical_frobenius_sum_residue (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) {z : ℂ} (hz : R*‖z‖ < 1) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusSum w s z)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalFrobeniusResidue w N*z^N*physicalFrobeniusSum w ((N:ℂ)/2) z)) := by
  rw [←physical_reflected_residue_sum w N hC hR hw hz]
  exact physical_frobenius_sum_residue_limit w N hw0 hN hC hR hw hz

/-- Both actual parity potentials now have a local analytic series family
with the 2N-normalized resonant residue. The physical ODE/Jost identification
is an additional interface, not a premise asserting a residue estimate. -/
theorem physical_rw_sum_residue (L : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusSum (physicalRWCoeff L) s z)
        (𝓝[≠] (-(N:ℂ)/2))
        (𝓝 (physicalFrobeniusResidue (physicalRWCoeff L) N*z^N*
          physicalFrobeniusSum (physicalRWCoeff L) ((N:ℂ)/2) z)) := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  refine ⟨R⁻¹,inv_pos.mpr hR,?_⟩
  intro z hz
  apply physical_frobenius_sum_residue _ N (physical_rw_coeff_zero L) hN hC hR hb
  calc
    R*‖z‖ < R*R⁻¹ := mul_lt_mul_of_pos_left hz hR
    _ = 1 := mul_inv_cancel₀ hR.ne'

theorem physical_zerilli_sum_residue {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (hN : 0 < N) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusSum (physicalZerilliCoeff lam) s z)
        (𝓝[≠] (-(N:ℂ)/2))
        (𝓝 (physicalFrobeniusResidue (physicalZerilliCoeff lam) N*z^N*
          physicalFrobeniusSum (physicalZerilliCoeff lam) ((N:ℂ)/2) z)) := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam 0 (by simp))
  refine ⟨R⁻¹,inv_pos.mpr hR,?_⟩
  intro z hz
  apply physical_frobenius_sum_residue _ N (physical_zerilli_coeff_zero lam) hN hC hR hb
  calc
    R*‖z‖ < R*R⁻¹ := mul_lt_mul_of_pos_left hz hR
    _ = 1 := mul_inv_cancel₀ hR.ne'

end RWZ
