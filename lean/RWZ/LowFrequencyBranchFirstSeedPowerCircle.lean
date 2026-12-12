import RWZ.LowFrequencyBranchFirstSeedPowerReal

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

theorem power_primitive_radial_comparison (n : ℕ) {f F : ℂ→ℂ}
    (hd : ∀ Z : ℂ,0<Z.re → HasDerivAt F (f Z) Z)
    {R C : ℝ} (hR : 0<R) (hC : 0≤C)
    (hb : ∀ Z : ℂ,0<Z.re → R≤‖Z‖ → ‖f Z‖≤C/‖Z‖^(n+2))
    {w : ℂ} (hw : 0<w.re) (hnorm : 2*R≤‖w‖) :
    ‖F w-F (‖w‖:ℂ)‖≤(2*C*2^(n+2))/‖w‖^(n+1) := by
  have hr : 0<‖w‖ := (by linarith : (0:ℝ)<2*R).trans_le hnorm
  have hbound (z : ℂ) (hz : z∈segment ℝ (‖w‖:ℂ) w) :
      ‖f z‖≤(C*2^(n+2))/‖w‖^(n+2) := by
    obtain ⟨hzr,hzlo,_hzhi⟩ := FreePath.actual_radial_segment_geometry hw hz
    have hcut : R≤‖z‖ := by linarith
    calc
      _ ≤ C/‖z‖^(n+2) := hb z hzr hcut
      _ ≤ C/(‖w‖/2)^(n+2) := div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_left₀ (by positivity) hzlo (n+2))
      _ = _ := by rw [div_pow,div_div_eq_mul_div]
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z (FreePath.actual_radial_segment_geometry hw hz).1).hasDerivWithinAt)
    hbound (convex_segment (‖w‖:ℂ) w) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hdist : ‖w-(‖w‖:ℂ)‖≤2*‖w‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),two_mul] using
      norm_sub_le w (‖w‖:ℂ)
  calc
    _ ≤ ((C*2^(n+2))/‖w‖^(n+2))*‖w-(‖w‖:ℂ)‖ := hh
    _ ≤ ((C*2^(n+2))/‖w‖^(n+2))*(2*‖w‖) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by
      rw [show n+2=(n+1)+1 by omega,pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      field_simp [hr.ne']
      ring

theorem power_primitive_exterior_bound (n : ℕ) {f F : ℂ→ℂ}
    (ha : AnalyticOnNhd ℂ f {Z:ℂ | 0<Z.re})
    (hd : ∀ Z : ℂ,0<Z.re → HasDerivAt F (f Z) Z)
    {R C : ℝ} (hR : 0<R) (hC : 0≤C)
    (hb : ∀ Z : ℂ,0<Z.re → R≤‖Z‖ → ‖f Z‖≤C/‖Z‖^(n+2))
    {w : ℂ} (hw : 0<w.re) (hnorm : 2*R≤‖w‖) :
    ‖F w-powerInfinity F‖≤(2*C*2^(n+2)+C)/‖w‖^(n+1) := by
  have hnormR : R≤‖w‖ := by linarith
  have hw0 : 0<‖w‖ := hR.trans_le hnormR
  have hr := power_real_primitive_bound n ha hd hR hC hb hnormR
  have hCdiv : C/(((n+1:ℕ):ℝ)*‖w‖^(n+1))≤C/‖w‖^(n+1) := by
    apply div_le_div_of_nonneg_left hC (by positivity)
    have hn : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    nlinarith [pow_nonneg (norm_nonneg w) (n+1)]
  calc
    _ ≤ ‖F w-F (‖w‖:ℂ)‖+‖F (‖w‖:ℂ)-powerInfinity F‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (F w-F (‖w‖:ℂ)) (F (‖w‖:ℂ)-powerInfinity F)
    _ ≤ (2*C*2^(n+2))/‖w‖^(n+1)+C/‖w‖^(n+1) :=
      add_le_add (power_primitive_radial_comparison n hd hR hC hb hw hnorm) (hr.trans hCdiv)
    _ = _ := by ring

end RWZ.LowFrequencyBranchFirst.SeedBasis
