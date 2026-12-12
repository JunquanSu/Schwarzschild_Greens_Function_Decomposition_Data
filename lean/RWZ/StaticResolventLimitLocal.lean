import RWZ.StaticResolventLimitComparison

namespace RWZ
open Set Filter Finset Metric
open scoped Topology
set_option maxHeartbeats 2000000

theorem static_resolvent_coeff_zero_uniform (w : ℕ → ℂ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s in 𝓝 (0:ℂ), ∀ m, ‖physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(1:ℝ)+C+1)
  let P := 1+∑ l ∈ range M, (‖physicalFrobeniusCoeff w 0 l‖+1)/R^l
  have hP : 1 ≤ P := by
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun l _ => div_nonneg (by positivity) (pow_pos hR l).le)
  have hfinite : ∀ᶠ s in 𝓝 (0:ℂ), ∀ l ∈ range M, ‖physicalFrobeniusCoeff w s l‖ ≤ P*R^l := by
    rw [eventually_all_finset]
    intro l hl
    have hc := (physical_frobenius_coeff_analytic w l 0 (fun j hj _ => by
      simpa using (Nat.cast_ne_zero.mpr hj.ne' : (j:ℂ) ≠ 0))).continuousAt.norm
    have hb := hc.eventually (eventually_lt_nhds (lt_add_one ‖physicalFrobeniusCoeff w 0 l‖))
    filter_upwards [hb] with s hs
    have hp := single_le_sum (fun l (_ : l ∈ range M) =>
      div_nonneg (show 0 ≤ ‖physicalFrobeniusCoeff w 0 l‖+1 by positivity) (pow_pos hR l).le) hl
    have he : ‖physicalFrobeniusCoeff w 0 l‖+1 ≤ P*R^l := by
      apply (div_le_iff₀ (pow_pos hR l)).mp
      dsimp [P]
      linarith
    exact hs.le.trans he
  have hS : ∀ᶠ s in 𝓝 (0:ℂ), ‖s‖ ≤ 1 :=
    ((continuous_norm.tendsto (0:ℂ)).eventually (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < 1))).mono
      (fun _ h => h.le)
  refine ⟨P,lt_of_lt_of_le zero_lt_one hP,?_⟩
  filter_upwards [hfinite,hS] with s hf hs
  apply physical_frobenius_uniform_tail w _ s M hC hR (le_trans zero_le_one hP) hs hM hw
  · intro l hl
    exact hf l (mem_range.mpr hl)
  · intro m hm
    have h := physical_frobenius_regularized_recurrence w s (s-1) hm
    simpa only [sub_sub_cancel,one_mul] using h

theorem static_resolvent_euler_zero_limit (w : ℕ → ℂ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) :
    Tendsto (fun s => physicalFrobeniusEulerSum w s k z) (𝓝 (0:ℂ))
      (𝓝 (physicalFrobeniusEulerSum w 0 k z)) := by
  obtain ⟨P,hP,hb⟩ := static_resolvent_coeff_zero_uniform w hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  apply tendsto_tsum_of_dominated_convergence hg
  · intro m
    exact ((physical_frobenius_coeff_analytic w m 0 (fun j hj _ => by
      simpa using (Nat.cast_ne_zero.mpr hj.ne' : (j:ℂ) ≠ 0))).continuousAt.tendsto.const_mul ((m:ℂ)^k)).mul_const (z^m)
  · filter_upwards [hb] with s hs m
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
    calc
      _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs m) (by positivity)) (by positivity)
      _ = _ := by rw [mul_pow]; ring

/-- Genuine local parameter continuity at zero, derived from the actual
source recurrence plus the entire finite-interval propagator. -/
theorem static_resolvent_canonical_zero_limit (d : PhysicalHorizonExpansion) (x : ℝ) :
    Tendsto (fun s => canonicalHorizon d s x) (𝓝 (0:ℂ)) (𝓝 (canonicalHorizon d 0 x)) := by
  let a := horizonExpansionAnchor d
  have ha : d.R*‖-Complex.exp (a:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using horizon_expansion_domain d a (by dsimp [a,horizonExpansionAnchor]; linarith)
  have hF := static_resolvent_euler_zero_limit d.w d.C_pos d.R_pos d.bound 0 ha
  have hG := static_resolvent_euler_zero_limit d.w d.C_pos d.R_pos d.bound 1 ha
  have hp : Tendsto (fun s : ℂ => Complex.exp (s*(a:ℂ))) (𝓝 0) (𝓝 (Complex.exp (0*(a:ℂ)))) :=
    (by fun_prop : Continuous (fun s : ℂ => Complex.exp (s*(a:ℂ)))).continuousAt.tendsto
  have hH : Tendsto (fun s => physicalFrobeniusHorizon d.w s a) (𝓝 (0:ℂ))
      (𝓝 (physicalFrobeniusHorizon d.w 0 a)) := hp.mul hF
  have hJ : Tendsto (fun s => physicalFrobeniusHorizonState d.w s a) (𝓝 (0:ℂ))
      (𝓝 (physicalFrobeniusHorizonState d.w 0 a)) := hp.mul ((tendsto_id.mul hF).add hG)
  have hc (v : RadialState) : Differentiable ℂ (fun s => physicalRadialPropagator d.V s a x v) :=
    fun s => (physical_radial_propagator_entire d.continuous a x s).clm_apply (differentiableAt_const v)
  have h := (hH.mul ((hc (1,0)).fst.continuous.continuousAt.tendsto)).add
    (hJ.mul ((hc (0,1)).fst.continuous.continuousAt.tendsto))
  have he (s : ℂ) : canonicalHorizon d s x =
      physicalFrobeniusHorizon d.w s a*(physicalRadialPropagator d.V s a x (1,0)).1+
      physicalFrobeniusHorizonState d.w s a*(physicalRadialPropagator d.V s a x (0,1)).1 := by
    change (physicalRadialPropagator d.V s a x (_, _)).1 = _
    rw [physical_radial_propagator_columns]
    rfl
  convert h using 1
  · funext s
    exact he s
  · rw [he 0]

end RWZ
