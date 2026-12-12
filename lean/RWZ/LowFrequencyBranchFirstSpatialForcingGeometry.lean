import RWZ.LowFrequencyBranchFirstSpatialForcingExterior

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

theorem actual_rhp_far_domain :
    ∃ R : ℝ,8<R ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ → Z∈exteriorFarDomain := by
  obtain ⟨R,hR,hdom⟩ := exterior_far_sector_threshold
  refine ⟨R,hR,fun Z hZ hnorm => hdom Z hnorm ?_⟩
  by_contra he
  simp only [exteriorFarSector,not_or,not_lt] at he
  have hn : 0<‖Z‖ := (by linarith : (0:ℝ)<R).trans_le hnorm
  have hs : Z.re^2+Z.im^2=‖Z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hre : Z.re^2≤(‖Z‖/2)^2 := (sq_le_sq₀ hZ.le (by positivity)).mpr he.1
  have him : Z.im^2≤(‖Z‖/2)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg Z.im) (by positivity : 0≤‖Z‖/2)).mpr he.2
    simpa only [sq_abs] using hh
  nlinarith [sq_pos_of_pos hn]

/-- The actual radius and principal logarithm are uniformly controlled
throughout the far spatial RHP, including near its imaginary boundary. -/
theorem actual_spatial_far_log_geometry :
    ∃ R : ℝ,8<R ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖Z‖/2≤‖exteriorAnalyticRho Z‖ ∧
        ‖Complex.log (exteriorAnalyticRho Z-1)‖≤Real.log (3*‖Z‖)+Real.pi := by
  obtain ⟨R,hR,hdom⟩ := actual_rhp_far_domain
  refine ⟨R,hR,fun Z hZ hnorm => ?_⟩
  have hf := exterior_far_inverse Z (hdom Z hZ hnorm)
  rw [←exterior_analytic_rho_far Z (hdom Z hZ hnorm)] at hf
  have hNZ : 8<‖Z‖ := hR.trans_le hnorm
  let r := exteriorAnalyticRho Z
  have hlo : 3*‖Z‖/4≤‖r‖ := hf.2.2.2
  have hup : ‖r‖≤9*‖Z‖/8 := by
    have hh : ‖r‖≤‖r-Z‖+‖Z‖ := by simpa only [sub_add_cancel] using norm_add_le (r-Z) Z
    have hd : ‖r-Z‖≤‖Z‖/8 := hf.2.1
    linarith
  have hqlo : 1≤‖r-1‖ := by
    have hh := norm_sub_norm_le r (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  have hqhi : ‖r-1‖≤3*‖Z‖ := by
    have hh := norm_sub_le r (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  refine ⟨by linarith,?_⟩
  exact (exterior_inverse_log_norm hqlo).trans
    (add_le_add_right (Real.log_le_log (by linarith : 0<‖r-1‖) hqhi) _)

theorem actual_regular_forcing_coordinate_bound (ell : ℕ) (hell : 2≤ell) (a : ℂ) :
    ∃ R C : ℝ,8<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖regularForcing ell a Z‖≤C*(Real.log (3*‖Z‖)+Real.pi+1)^2/‖Z‖^2 := by
  obtain ⟨R0,C,hR0,hC,hbound⟩ := actual_regular_forcing_spatial_exterior_bound ell hell a
  obtain ⟨R1,hR1,hgeom⟩ := actual_spatial_far_log_geometry
  refine ⟨max R0 R1,4*C,lt_of_lt_of_le hR1 (le_max_right _ _),by positivity,fun Z hZ hnorm => ?_⟩
  have hNZ : 0<‖Z‖ := (by linarith : (0:ℝ)<R1).trans_le ((le_max_right _ _).trans hnorm)
  have hg := hgeom Z hZ ((le_max_right _ _).trans hnorm)
  have hH : (‖Complex.log (exteriorAnalyticRho Z-1)‖+1)^2≤
      (Real.log (3*‖Z‖)+Real.pi+1)^2 := by
    apply (sq_le_sq₀ (by positivity) (by linarith [norm_nonneg (Complex.log (exteriorAnalyticRho Z-1))])).mpr
    linarith [hg.2]
  calc
    _ ≤ C*(‖Complex.log (exteriorAnalyticRho Z-1)‖+1)^2/‖exteriorAnalyticRho Z‖^2 :=
      hbound Z hZ ((le_max_left _ _).trans hnorm)
    _ ≤ C*(Real.log (3*‖Z‖)+Real.pi+1)^2/(‖Z‖/2)^2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hH hC.le) (by positivity)
        (pow_le_pow_left₀ (by positivity) hg.1 2)
    _ = _ := by field_simp;ring

end RWZ.LowFrequencyBranchFirst.SpatialForcing
