import RWZ.ComplexHorizonResidue

namespace RWZ
open Complex Filter Set PowerSeries Finset
open scoped Topology
set_option maxHeartbeats 800000

theorem complex_horizon_euler_summable (w : ℕ → ℂ) (s : ℂ) (k : ℕ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {q : ℂ} (hq : R*‖q‖ < 1) :
    Summable (fun m : ℕ => (m:ℂ)^k*physicalFrobeniusCoeff w s m*q^m) := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound w s hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖q‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
  intro m
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (m:ℝ)^k*(P*R^m)*‖q‖^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb m) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Polynomial weights remain summably dominated on the SAME spatial
disk. This proves actual state-residue limits without differentiating an
uncontrolled pointwise limit. -/
theorem complex_horizon_euler_residue_limit (w : ℕ → ℂ) (N k : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) {q : ℂ} (hq : R*‖q‖ < 1) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusEulerSum w s k q)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (∑' (m : ℕ), (m:ℂ)^k*coeff ℂ m (physicalReflectedResidueSeries w N)*q^m)) := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_regularized_uniform w N hw0 hN hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖q‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have ht := tendsto_tsum_of_dominated_convergence hg
    (fun m => ((physical_frobenius_all_residue_limits w N hw0 hN m).const_mul ((m:ℂ)^k)).mul_const (q^m))
    (hb.mono (fun s hs m => by
      rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖q‖^m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring))
  convert ht using 1
  ext s
  rw [physicalFrobeniusEulerSum,←tsum_mul_left]
  congr 1
  ext m
  ring

theorem complex_horizon_reflected_euler_sum (w : ℕ → ℂ) (N : ℕ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {q : ℂ} (hq : R*‖q‖ < 1) :
    (∑' (m : ℕ), (m:ℂ)*coeff ℂ m (physicalReflectedResidueSeries w N)*q^m) =
      physicalFrobeniusResidue w N*q^N*((N:ℂ)*physicalFrobeniusEulerSum w ((N:ℂ)/2) 0 q+
        physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 q) := by
  let f := fun (m : ℕ) => (m:ℂ)*coeff ℂ m (physicalReflectedResidueSeries w N)*q^m
  have h0 := (complex_horizon_euler_summable w ((N:ℂ)/2) 0 hC hR hw hq).hasSum
  have h1 := (complex_horizon_euler_summable w ((N:ℂ)/2) 1 hC hR hw hq).hasSum
  have hs := ((h0.mul_left (N:ℂ)).add h1).mul_left (physicalFrobeniusResidue w N*q^N)
  have hshift : HasSum (fun n => f (n+N))
      (physicalFrobeniusResidue w N*q^N*((N:ℂ)*physicalFrobeniusEulerSum w ((N:ℂ)/2) 0 q+
        physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 q)) := by
    convert hs using 1
    ext n
    simp only [f,physical_reflected_residue_coeff,show N ≤ n+N by omega,ite_true,
      Nat.add_sub_cancel,pow_add,Nat.cast_add,pow_zero,pow_one,one_mul]
    ring
  have hzero : ∑ m ∈ range N, f m = 0 := by
    apply sum_eq_zero
    intro m hm
    dsimp [f]
    rw [physical_reflected_residue_prefix w N m (mem_range.mp hm),mul_zero,zero_mul]
  have hall := (hasSum_nat_add_iff N).mp hshift
  simpa only [f,hzero,add_zero] using hall.tsum_eq

theorem complex_horizon_frobenius_state_residue (w : ℕ → ℂ) (N : ℕ) (X : ℂ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (hX : R*‖-Complex.exp X‖ < 1) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizonState w s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue w N*physicalFrobeniusHorizonState w ((N:ℂ)/2) X)) := by
  let q := -Complex.exp X
  have h0 := physical_frobenius_sum_residue w N hw0 hN hC hR hw hX
  have h1 := complex_horizon_euler_residue_limit w N 1 hw0 hN hC hR hw hX
  simp only [pow_one] at h1
  rw [complex_horizon_reflected_euler_sum w N hC hR hw hX] at h1
  have hp : Tendsto (fun s : ℂ => Complex.exp (s*X)) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (Complex.exp ((-(N:ℂ)/2)*X))) :=
    (by fun_prop : Continuous (fun s : ℂ => Complex.exp (s*X))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht := hp.mul (((tendsto_id.mono_left nhdsWithin_le_nhds).mul h0).add h1)
  have heuler (s z : ℂ) : physicalFrobeniusSum w s z = physicalFrobeniusEulerSum w s 0 z := by
    simp [physicalFrobeniusEulerSum,physicalFrobeniusSum]
  have he : Complex.exp ((-(N:ℂ)/2)*X)*(-Complex.exp X)^N =
      (-1:ℂ)^N*Complex.exp (((N:ℂ)/2)*X) := by
    rw [show -Complex.exp X = (-1)*Complex.exp X by ring,mul_pow,←Complex.exp_nat_mul]
    calc
      _ = (-1:ℂ)^N*(Complex.exp ((-(N:ℂ)/2)*X)*Complex.exp ((N:ℂ)*X)) := by ring
      _ = _ := by rw [←Complex.exp_add]; congr 2; ring
  convert ht using 1
  · ext s
    simp only [physicalFrobeniusHorizonState,heuler,id_eq]
    ring
  · congr 1
    simp only [physicalFrobeniusHorizonState,physicalSourceResidue,heuler]
    linear_combination -(physicalFrobeniusResidue w N*
      (((N:ℂ)/2)*physicalFrobeniusEulerSum w ((N:ℂ)/2) 0 (-Complex.exp X)+
        physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 (-Complex.exp X)))*he

/-- BOTH physical state rows, including all finite resonances. The positive
state on the right is the actual tail Volterra Jost column, with the tail
choice already shown immaterial as a physical horizon germ. -/
theorem complex_horizon_frobenius_full_tail_residue (w : ℕ → ℂ) (V : ℝ → ℝ)
    (N : ℕ) (hN : 0 < N) (hV : MeasureTheory.Integrable V) (hVc : Continuous V)
    (hw0 : w 0 = 0) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (B : ℝ)
    (hsource : ∀ X < B, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    ∃ M : ℝ, M < B ∧ potentialMass (complexHorizonTailPotential V M) < ‖(N:ℂ)/2‖ ∧
      ∀ X < M,
        Tendsto (fun s : ℂ => ((s+(N:ℂ)/2)*physicalFrobeniusHorizon w s X,
          (s+(N:ℂ)/2)*physicalFrobeniusHorizonState w s X))
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue w N*complexHorizonIN
            (complexHorizonTailPotential V M) ((N:ℂ)/2) X,
            physicalSourceResidue w N*deriv (complexHorizonIN
              (complexHorizonTailPotential V M) ((N:ℂ)/2)) X)) := by
  have hs : 0 < ((N:ℂ)/2).re := by simp; exact_mod_cast hN
  obtain ⟨M,hMB,hsmall,hdom,hid⟩ := complex_horizon_frobenius_tail_identification w V
    ((N:ℂ)/2) hs hV hVc hw0 hC hR hw B hsource
  refine ⟨M,hMB,hsmall,?_⟩
  intro X hX
  have he := hid hX
  dsimp only at he
  have heq : (fun Y : ℝ => physicalFrobeniusHorizon w ((N:ℂ)/2) Y) =ᶠ[𝓝 X]
      complexHorizonIN (complexHorizonTailPotential V M) ((N:ℂ)/2) := by
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact hid hY
  have hder := ((physical_frobenius_horizon_derivative w ((N:ℂ)/2) X
    hC hR hw (hdom X hX)).comp_ofReal).deriv
  have hstate : physicalFrobeniusHorizonState w ((N:ℂ)/2) X =
      deriv (complexHorizonIN (complexHorizonTailPotential V M) ((N:ℂ)/2)) X := by
    rw [←hder]
    exact heq.deriv_eq
  have h0 := physical_frobenius_horizon_residue w N X hw0 hN hC hR hw (hdom X hX)
  have h1 := complex_horizon_frobenius_state_residue w N X hw0 hN hC hR hw (hdom X hX)
  rw [he] at h0
  rw [hstate] at h1
  exact h0.prodMk_nhds h1

end RWZ
