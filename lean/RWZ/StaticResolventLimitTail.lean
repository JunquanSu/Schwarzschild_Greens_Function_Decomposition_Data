import RWZ.StaticResolventLimitPhysical

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

theorem static_resolvent_static_positive (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    0 < staticInfinityHorizon p ell x :=
  lt_of_lt_of_le (pow_pos (lt_trans zero_lt_one (exterior_rho_gt_one x)) _)
    (static_infinity_horizon_ge_cube p ell hell x)

theorem static_resolvent_uniform_comparison (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, a ≤ x →
      staticInfinityHorizon p ell x/2 ≤ staticResolventHorizon p ell hell s x := by
  have hPa := static_resolvent_static_positive p ell hell a
  have hlocal := (static_resolvent_horizon_local_limit p ell hell a).eventually
    (eventually_gt_nhds (show staticInfinityHorizon p ell a/2 < staticInfinityHorizon p ell a by linarith))
  filter_upwards [hlocal.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hlocal hs
  intro x hx
  have hP := static_resolvent_static_positive p ell hell x
  have hc := static_resolvent_comparison (static_resolvent_static_positive p ell hell)
    (static_resolvent_actual_ratio_monotone p ell hell hs) a x hx
  have ha : (1/2:ℝ) ≤ staticResolventHorizon p ell hell s a/staticInfinityHorizon p ell a :=
    (le_div_iff₀ hPa).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right ha hP.le]

theorem static_resolvent_inverse_square_bound {h p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hh : c*p ≤ h) : (h^2)⁻¹ ≤ (c^2)⁻¹*(p^2)⁻¹ := by
  have hcp : 0 < c*p := mul_pos hc hp
  have hs : (c*p)^2 ≤ h^2 := by nlinarith [sq_nonneg (h-c*p)]
  have hi := inv_anti₀ (pow_pos hcp 2) hs
  simpa only [mul_pow,mul_inv_rev,mul_comm] using hi

theorem static_resolvent_tail_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) (a : ℝ) :
    IntegrableOn (fun x => (staticResolventHorizon p ell hell s x^2)⁻¹) (Ioi a) := by
  let c := staticResolventHorizon p ell hell s a/staticInfinityHorizon p ell a
  have hc : 0 < c := div_pos (static_resolvent_horizon_positive p ell hell hs a)
    (static_resolvent_static_positive p ell hell a)
  have hd := (static_resolvent_horizon_state p ell hell hs).1
  have hcont : Continuous (staticResolventHorizon p ell hell s) :=
    continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  apply ((static_infinity_actual_tail_finite p ell hell a).const_mul ((c^2)⁻¹)).mono'
    ((static_infinity_inverse_square_continuous hcont (static_resolvent_horizon_positive p ell hell hs)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact static_resolvent_inverse_square_bound (static_resolvent_static_positive p ell hell x) hc
    (static_resolvent_comparison (static_resolvent_static_positive p ell hell)
      (static_resolvent_actual_ratio_monotone p ell hell hs) a x hx.le)

theorem static_resolvent_uniform_inverse_square (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, a ≤ x →
      (staticResolventHorizon p ell hell s x^2)⁻¹ ≤ 4*(staticInfinityHorizon p ell x^2)⁻¹ := by
  filter_upwards [static_resolvent_uniform_comparison p ell hell a] with s hs x hx
  have hh := static_resolvent_inverse_square_bound (static_resolvent_static_positive p ell hell x)
    (by norm_num : (0:ℝ)<1/2) (show (1/2:ℝ)*staticInfinityHorizon p ell x ≤ staticResolventHorizon p ell hell s x by linarith [hs x hx])
  norm_num at hh
  exact hh

theorem static_resolvent_inverse_tail_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) :
    Tendsto (fun s => staticInfinityTail (staticResolventHorizon p ell hell s) a)
      (𝓝[>] (0:ℝ)) (𝓝 (staticInfinityTail (staticInfinityHorizon p ell) a)) := by
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable
      (fun x => (staticResolventHorizon p ell hell s x^2)⁻¹) (volume.restrict (Ioi a)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (static_resolvent_tail_integrable p ell hell hs a).aestronglyMeasurable
  have hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume.restrict (Ioi a),
      ‖(staticResolventHorizon p ell hell s x^2)⁻¹‖ ≤ 4*(staticInfinityHorizon p ell x^2)⁻¹ := by
    filter_upwards [static_resolvent_uniform_inverse_square p ell hell a] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hs x hx.le
  have hl : ∀ᵐ x ∂volume.restrict (Ioi a), Tendsto
      (fun s => (staticResolventHorizon p ell hell s x^2)⁻¹) (𝓝[>] (0:ℝ))
      (𝓝 ((staticInfinityHorizon p ell x^2)⁻¹)) := by
    apply Eventually.of_forall
    intro x
    exact (((static_resolvent_horizon_local_limit p ell hell x).pow 2).inv₀
      (pow_ne_zero _ (static_resolvent_static_positive p ell hell x).ne')).mono_left nhdsWithin_le_nhds
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x => 4*(staticInfinityHorizon p ell x^2)⁻¹) hm hb
    ((static_infinity_actual_tail_finite p ell hell a).const_mul 4) hl

end RWZ
