import RWZ.PhysicalFrobeniusPropagationLocalState

namespace RWZ
open Set Filter Finset Metric PowerSeries
open scoped Topology
set_option maxHeartbeats 1000000

theorem frobenius_regularized_coeff_analytic (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) (m : ℕ) :
    AnalyticAt ℂ (fun s : ℂ => (s+(N:ℂ)/2)^2*physicalFrobeniusCoeff w s m) (-(N:ℂ)/2) := by
  let t : ℂ := -(N:ℂ)/2
  have hd : ∀ᶠ s in 𝓝[≠] t,
      DifferentiableAt ℂ (fun s : ℂ => (s+(N:ℂ)/2)^2*physicalFrobeniusCoeff w s m) s := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds t (by norm_num : (0:ℝ)<1/4)),self_mem_nhdsWithin] with s hs hne
    exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (s+(N:ℂ)/2)^2) s).mul
      ((physical_frobenius_coeff_analytic w m s (fun j _ _ =>
        physical_frobenius_local_clearance N hs hne j)).differentiableAt)
  have hp : Tendsto (fun s : ℂ => s+(N:ℂ)/2) (𝓝[≠] t) (𝓝 0) := by
    convert (tendsto_id.mono_left nhdsWithin_le_nhds).add_const ((N:ℂ)/2) using 1 <;> dsimp [t] <;> ring
  have hr := physical_frobenius_all_residue_limits w N hw0 hN m
  have hc : ContinuousAt (fun s : ℂ => (s+(N:ℂ)/2)^2*physicalFrobeniusCoeff w s m) t := by
    rw [ContinuousAt,←nhdsNE_sup_pure,tendsto_sup]
    refine ⟨?_,tendsto_pure_nhds _ _⟩
    have ht := hp.mul hr
    convert ht using 1
    · funext s; ring
    · simp [t,neg_div]
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc

theorem frobenius_euler_sum_meromorphic (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) :
    MeromorphicAt (fun s => physicalFrobeniusEulerSum w s k z) (-(N:ℂ)/2) := by
  let t : ℂ := -(N:ℂ)/2
  obtain ⟨P,hP,hb⟩ := physical_frobenius_regularized_uniform w N hw0 hN hC hR hw
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhdsWithin_iff.mp hb
  let U := ball t (min δ (1/4))
  have hU : IsOpen U := isOpen_ball
  have htU : t ∈ U := mem_ball_self (lt_min hδ (by norm_num))
  let F := fun (m : ℕ) (s : ℂ) => (s+(N:ℂ)/2)^2*((m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m)
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have hd (m : ℕ) : DifferentiableOn ℂ (F m) U := by
    intro s hs
    by_cases he : s = t
    · subst s
      have h := (frobenius_regularized_coeff_analytic w N hw0 hN m).differentiableAt
      have h' := (h.const_mul ((m:ℂ)^k)).mul_const (z^m)
      convert h'.differentiableWithinAt using 1
      funext s
      dsimp [F]
      ring
    · have hc := (physical_frobenius_coeff_analytic w m s (fun j _ _ =>
        physical_frobenius_local_clearance N (lt_of_lt_of_le hs (min_le_right _ _)) he j)).differentiableAt
      exact ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (s+(N:ℂ)/2)^2) s).mul
        ((hc.const_mul ((m:ℂ)^k)).mul_const (z^m))).differentiableWithinAt
  have hbound (m : ℕ) (s : ℂ) (hs : s ∈ U) : ‖F m s‖ ≤ P*((m:ℝ)^k*(R*‖z‖)^m) := by
    by_cases he : s = t
    · subst s
      simp only [F,t,neg_div,neg_add_cancel,pow_two,zero_mul,norm_zero]
      positivity
    · have hpref := hδb ⟨mem_ball.mpr (lt_of_lt_of_le hs (min_le_left _ _)),he⟩ m
      have heps : ‖s+(N:ℂ)/2‖ ≤ 1 := by
        have hdist : dist s t < 1/4 := lt_of_lt_of_le hs (min_le_right _ _)
        have hn : s+(N:ℂ)/2 = s-t := by dsimp [t]; ring
        rw [hn,←dist_eq_norm]
        linarith
      have hreg : ‖(s+(N:ℂ)/2)^2*physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
        rw [pow_two,mul_assoc,norm_mul]
        exact (mul_le_mul heps hpref (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      have heq : F m s = (m:ℂ)^k*((s+(N:ℂ)/2)^2*physicalFrobeniusCoeff w s m)*z^m := by dsimp [F]; ring
      rw [heq,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hreg (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  have hsum := Complex.differentiableOn_tsum_of_summable_norm hg hd hU hbound
  have ha := hsum.analyticOnNhd hU t htU
  have heq : (fun s => ∑' m, F m s) =
      (fun s : ℂ => (s+(N:ℂ)/2)^2*physicalFrobeniusEulerSum w s k z) := by
    funext s
    rw [physicalFrobeniusEulerSum,←tsum_mul_left]
  rw [heq] at ha
  refine ⟨2,?_⟩
  convert ha using 1
  funext s
  simp only [smul_eq_mul,t,neg_div,sub_neg_eq_add]

theorem frobenius_horizon_state_meromorphic (w : ℕ → ℂ) (N : ℕ) (X : ℂ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (hX : R*‖-Complex.exp X‖ < 1) :
    MeromorphicAt (fun s => physicalFrobeniusHorizonState w s X) (-(N:ℂ)/2) := by
  have hF := frobenius_euler_sum_meromorphic w N hw0 hN hC hR hw 0 hX
  have hG := frobenius_euler_sum_meromorphic w N hw0 hN hC hR hw 1 hX
  have hp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*X)) (-(N:ℂ)/2) := by fun_prop
  exact hp.meromorphicAt.mul' (((analyticAt_id : AnalyticAt ℂ id (-(N:ℂ)/2)).meromorphicAt.mul' hF).add' hG)

end RWZ
