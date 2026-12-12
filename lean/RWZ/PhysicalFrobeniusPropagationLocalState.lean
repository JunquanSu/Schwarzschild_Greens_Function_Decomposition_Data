import RWZ.PhysicalFrobeniusPropagationTransport

namespace RWZ
open Set Filter Finset PowerSeries
open scoped Topology
set_option maxHeartbeats 1000000

theorem frobenius_euler_weight_summable (w : ℕ → ℂ) (s : ℂ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j) (k : ℕ)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    Summable (fun m : ℕ => ‖(m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m‖) := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound w s hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
  intro m
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb m) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem frobenius_euler_residue_limit (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusEulerSum w s k z)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (∑' m : ℕ, (m:ℂ)^k*coeff ℂ m (physicalReflectedResidueSeries w N)*z^m)) := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_regularized_uniform w N hw0 hN hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have ht := tendsto_tsum_of_dominated_convergence hg
    (fun m => ((physical_frobenius_all_residue_limits w N hw0 hN m).const_mul ((m:ℂ)^k)).mul_const (z^m))
    (hb.mono (fun s hs m => by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring))
  convert ht using 1
  funext s
  rw [physicalFrobeniusEulerSum,←tsum_mul_left]
  apply tsum_congr
  intro m
  ring

theorem frobenius_reflected_euler_sum (w : ℕ → ℂ) (N : ℕ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    (∑' m : ℕ, (m:ℂ)^1*coeff ℂ m (physicalReflectedResidueSeries w N)*z^m) =
      physicalFrobeniusResidue w N*z^N*
        ((N:ℂ)*physicalFrobeniusSum w ((N:ℂ)/2) z+physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 z) := by
  let f := fun m : ℕ => (m:ℂ)^1*coeff ℂ m (physicalReflectedResidueSeries w N)*z^m
  have h0 := (physical_frobenius_local_summable w ((N:ℂ)/2) hC hR hw hz).of_norm.hasSum
  have h1 := (frobenius_euler_weight_summable w ((N:ℂ)/2) hC hR hw 1 hz).of_norm.hasSum
  have hshift : HasSum (fun n => f (n+N))
      (physicalFrobeniusResidue w N*z^N*
        ((N:ℂ)*physicalFrobeniusSum w ((N:ℂ)/2) z+physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 z)) := by
    convert ((h0.mul_left (N:ℂ)).add h1).mul_left (physicalFrobeniusResidue w N*z^N) using 1
    funext n
    simp only [f,physical_reflected_residue_coeff,show N ≤ n+N by omega,ite_true,
      Nat.add_sub_cancel,Nat.cast_add,pow_one,pow_add]
    ring
  have hzero : ∑ m ∈ range N, f m = 0 := by
    apply sum_eq_zero
    intro m hm
    change (m:ℂ)^1*coeff ℂ m (physicalReflectedResidueSeries w N)*z^m = 0
    rw [physical_reflected_residue_prefix w N m (mem_range.mp hm),mul_zero,zero_mul]
  have hall := (hasSum_nat_add_iff N).mp hshift
  simpa only [hzero,add_zero] using hall.tsum_eq

/-- The derivative component of the local horizon residue is constructed
from the same normally convergent series, rather than assumed as state data. -/
theorem frobenius_horizon_state_residue (w : ℕ → ℂ) (N : ℕ) (X : ℂ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (hX : R*‖-Complex.exp X‖ < 1) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizonState w s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue w N*physicalFrobeniusHorizonState w ((N:ℂ)/2) X)) := by
  have hF := physical_frobenius_sum_residue w N hw0 hN hC hR hw hX
  have hG := frobenius_euler_residue_limit w N hw0 hN hC hR hw 1 hX
  rw [frobenius_reflected_euler_sum w N hC hR hw hX] at hG
  have hp : Tendsto (fun s : ℂ => Complex.exp (s*X)) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (Complex.exp ((-(N:ℂ)/2)*X))) :=
    (by fun_prop : Continuous (fun s : ℂ => Complex.exp (s*X))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht := hp.mul (((tendsto_id.mono_left nhdsWithin_le_nhds).mul hF).add hG)
  have heuler (s z : ℂ) : physicalFrobeniusEulerSum w s 0 z = physicalFrobeniusSum w s z := by
    simp [physicalFrobeniusEulerSum,physicalFrobeniusSum]
  have he : Complex.exp ((-(N:ℂ)/2)*X)*(-Complex.exp X)^N =
      (-1:ℂ)^N*Complex.exp (((N:ℂ)/2)*X) := by
    rw [show -Complex.exp X = (-1)*Complex.exp X by ring,mul_pow,←Complex.exp_nat_mul]
    calc
      _ = (-1:ℂ)^N*(Complex.exp ((-(N:ℂ)/2)*X)*Complex.exp ((N:ℂ)*X)) := by ring
      _ = _ := by rw [←Complex.exp_add]; congr 2; ring
  convert ht using 1
  · funext s
    rw [physicalFrobeniusHorizonState,heuler]
    simp only [id_eq]
    ring
  · congr 1
    rw [physicalFrobeniusHorizonState,heuler,physicalSourceResidue]
    have hh := congrArg (fun z => physicalFrobeniusResidue w N*z*
      (((N:ℂ)/2)*physicalFrobeniusSum w ((N:ℂ)/2) (-Complex.exp X)+
        physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 (-Complex.exp X))) he
    linear_combination -hh

end RWZ
