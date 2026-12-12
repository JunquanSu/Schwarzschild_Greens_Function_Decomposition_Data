import RWZ.LowFrequencyBranchFirstSpatialFarCanonical

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology

/-- The actual frozen far inverse covers the whole exterior of a
derived disk in the spatial RHP. No frequency-bank estimate or change
of logarithmic lift supplies this spatial conclusion. -/
theorem actual_spatial_far_threshold (ell : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Z : ℂ, 0 < Z.re → R ≤ ‖Z‖ →
      Z ∈ domain ell ∧ 3*‖Z‖/4 ≤ ‖exteriorAnalyticRho Z‖ := by
  obtain ⟨R,hR,hlog⟩ := exterior_far_log_threshold
  let C := max R (4*growth ell+1)
  have hC : 0 < C := lt_trans (by norm_num : (0:ℝ)<8) (hR.trans_le (le_max_left _ _))
  refine ⟨C,hC,fun Z hZ hnorm => ?_⟩
  have hn : 0 < ‖Z‖ := hC.trans_le hnorm
  have hsector : exteriorFarSector Z := by
    by_contra he
    simp only [exteriorFarSector,not_or,not_lt] at he
    have hnormsq : Z.re^2+Z.im^2=‖Z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
    have hre : Z.re^2 ≤ (‖Z‖/2)^2 := sq_le_sq₀ hZ.le (by positivity) |>.mpr he.1
    have him : Z.im^2 ≤ (‖Z‖/2)^2 := by
      have hh := sq_le_sq₀ (abs_nonneg Z.im) (by positivity : 0 ≤ ‖Z‖/2) |>.mpr he.2
      simpa only [sq_abs] using hh
    nlinarith [sq_pos_of_pos hn]
  have hfar : Z ∈ exteriorFarDomain := ⟨hR.trans_le ((le_max_left _ _).trans hnorm),
    hlog _ ((le_max_left _ _).trans hnorm),hsector⟩
  have hr := (exterior_far_inverse Z hfar).2.2.2
  rw [←exterior_analytic_rho_far Z hfar] at hr
  have hlarge : growth ell < ‖exteriorAnalyticRho Z‖ := by
    have hh := (le_max_right R (4*growth ell+1)).trans hnorm
    nlinarith [growth_pos ell]
  refine ⟨⟨hZ,?_⟩,hr⟩
  rw [norm_inv]
  simpa only [one_div] using one_div_lt_one_div_of_lt (growth_pos ell) hlarge

end RWZ.LowFrequencyBranchFirst.SpatialFar
