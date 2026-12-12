import RWZ.LowFrequencyBranchFirstSpatialFarDerivatives
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology NNReal ENNReal

theorem actual_coefficient_complex_recurrence (ell n : ℕ) :
    ((n:ℂ)+1)*((n:ℂ)+2*(ell:ℂ)+2)*(coefficient ell (n+1):ℂ)=
      ((n:ℂ)+(ell:ℂ)-1)*((n:ℂ)+(ell:ℂ)+3)*(coefficient ell n:ℂ) := by
  exact_mod_cast coefficient_recurrence ell n

/-- The constructed convergent series solves the transformed ACTUAL
zero-RW equation. Weighted sums follow from differentiated analytic
series and finite shifts; no termwise differentiation hypothesis. -/
theorem actual_profile_ode (ell : ℕ) (hell : 2 ≤ ell) {z : ℂ}
    (hz : z ∈ EMetric.ball (0:ℂ) (seriesRadius ell:ℝ≥0∞)) :
    z*(1-z)*deriv (deriv (profile ell)) z+
      (2*(ell:ℂ)+2-(2*(ell:ℂ)+3)*z)*deriv (profile ell) z-
        ((ell:ℂ)-1)*((ell:ℂ)+3)*profile ell z=0 := by
  let A := fun n : ℕ => (coefficient ell n:ℂ)
  have h0 : HasSum (fun n => A n*z^n) (profile ell z) := by
    simpa only [series_coeff] using scalar_coeff_hasSum (actual_profile_power_expansion ell hell) hz
  have h1 : HasSum (fun n => ((n+1:ℕ):ℂ)*A (n+1)*z^n) (deriv (profile ell) z) :=
    actual_profile_derivative_hasSum ell hell hz
  have h2 : HasSum (fun n => ((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ)*A (n+2)*z^n)
      (deriv (deriv (profile ell)) z) := actual_profile_second_hasSum ell hell hz
  have hn1 : HasSum (fun n : ℕ => (n:ℂ)*A n*z^n) (z*deriv (profile ell) z) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
    convert h1.mul_left z using 1
    funext n
    rw [pow_succ]
    ring
  have hn2 : HasSum (fun n : ℕ => (n:ℂ)*((n:ℂ)-1)*A n*z^n)
      (z^2*deriv (deriv (profile ell)) z) := by
    apply (hasSum_nat_add_iff' 2).mp
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Nat.cast_one,
      zero_mul,sub_self,mul_zero,add_zero,zero_add,sub_zero]
    convert h2.mul_left (z^2) using 1
    funext n
    rw [pow_add]
    push_cast
    ring
  have hnd : HasSum (fun n : ℕ => (n:ℂ)*((n:ℂ)+1)*A (n+1)*z^n)
      (z*deriv (deriv (profile ell)) z) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
    convert h2.mul_left z using 1
    funext n
    rw [pow_succ]
    push_cast
    ring
  have hleft : HasSum (fun n : ℕ => ((n:ℂ)+1)*((n:ℂ)+2*(ell:ℂ)+2)*A (n+1)*z^n)
      (z*deriv (deriv (profile ell)) z+(2*(ell:ℂ)+2)*deriv (profile ell) z) := by
    convert hnd.add (h1.mul_left (2*(ell:ℂ)+2)) using 1
    funext n
    push_cast
    ring
  have hright : HasSum (fun n : ℕ => ((n:ℂ)+(ell:ℂ)-1)*((n:ℂ)+(ell:ℂ)+3)*A n*z^n)
      (z^2*deriv (deriv (profile ell)) z+(2*(ell:ℂ)+3)*(z*deriv (profile ell) z)+
        (((ell:ℂ)-1)*((ell:ℂ)+3))*profile ell z) := by
    convert (hn2.add (hn1.mul_left (2*(ell:ℂ)+3))).add
      (h0.mul_left (((ell:ℂ)-1)*((ell:ℂ)+3))) using 1
    funext n
    ring
  have hterms : (fun n : ℕ => ((n:ℂ)+1)*((n:ℂ)+2*(ell:ℂ)+2)*A (n+1)*z^n)=
      (fun n : ℕ => ((n:ℂ)+(ell:ℂ)-1)*((n:ℂ)+(ell:ℂ)+3)*A n*z^n) := by
    funext n
    dsimp only [A]
    rw [actual_coefficient_complex_recurrence]
  rw [hterms] at hleft
  have he := hleft.unique hright
  linear_combination he

end RWZ.LowFrequencyBranchFirst.SpatialFar
