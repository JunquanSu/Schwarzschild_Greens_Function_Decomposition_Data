import RWZ.LowFrequencyBranchFirstSeedAnchorGrowth

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

theorem actual_base_primitive_uniform_bound (ell : ℕ) (hell : 2≤ell) :
    ∃ R : ℝ,0<R ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖SpatialForcing.regularForcingPrimitive ell 0 Z-SpatialForcing.firstForcingInfinity ell 0‖≤2 := by
  obtain ⟨R0,C,_hR0,_hC,hbound⟩ := SpatialForcing.actual_regular_primitive_radial_comparison ell hell 0
  let D := Real.log 3+Real.pi+1
  have hs : Tendsto (fun x : ℝ => C*(Real.log (3*x)+Real.pi+1)^2/x) atTop (𝓝 0) := by
    have h := (SpatialForcing.log_square_over_radius_limit D).const_mul C
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hx.ne']
    dsimp [D]
    ring
  have hp : Tendsto (fun x : ℝ =>
      ‖SpatialForcing.regularForcingPrimitive ell 0 (x:ℂ)-SpatialForcing.firstForcingInfinity ell 0‖)
      atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((SpatialForcing.actual_regular_primitive_real_limit ell hell 0).sub_const
        (SpatialForcing.firstForcingInfinity ell 0)).norm
  obtain ⟨R1,hR1⟩ := eventually_atTop.mp (hs.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1)))
  obtain ⟨R2,hR2⟩ := eventually_atTop.mp (hp.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨max R0 (max R1 (max R2 1)),lt_of_lt_of_le zero_lt_one
    ((le_max_right R2 1).trans ((le_max_right R1 _).trans (le_max_right R0 _))),
    fun Z hZ hnorm => ?_⟩
  have h0 := (le_max_left R0 _).trans hnorm
  have h1 := (le_max_left R1 _).trans ((le_max_right R0 _).trans hnorm)
  have h2 := (le_max_left R2 1).trans ((le_max_right R1 _).trans ((le_max_right R0 _).trans hnorm))
  have htri := norm_add_le
    (SpatialForcing.regularForcingPrimitive ell 0 Z-SpatialForcing.regularForcingPrimitive ell 0 (‖Z‖:ℂ))
    (SpatialForcing.regularForcingPrimitive ell 0 (‖Z‖:ℂ)-SpatialForcing.firstForcingInfinity ell 0)
  simp only [sub_add_sub_cancel] at htri
  exact htri.trans ((add_le_add ((hbound Z hZ h0).trans (hR1 ‖Z‖ h1)) (hR2 ‖Z‖ h2)).trans_eq (by norm_num))

theorem actual_seed_exterior_geometry :
    ∃ R : ℝ,8<R ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      2≤‖exteriorAnalyticRho Z‖ ∧ ‖exteriorAnalyticRho Z‖≤3*‖Z‖ ∧
        ‖Complex.log (exteriorAnalyticRho Z)‖≤Real.log (3*‖Z‖)+Real.pi := by
  obtain ⟨R,hR,hdom⟩ := SpatialForcing.actual_rhp_far_domain
  refine ⟨R,hR,fun Z hZ hnorm => ?_⟩
  have hf := exterior_far_inverse Z (hdom Z hZ hnorm)
  rw [←exterior_analytic_rho_far Z (hdom Z hZ hnorm)] at hf
  have h8 : 8<‖Z‖ := hR.trans_le hnorm
  have hlo : 2≤‖exteriorAnalyticRho Z‖ := by have h:=hf.2.2.2;linarith
  have hhi : ‖exteriorAnalyticRho Z‖≤3*‖Z‖ := by
    have hh : ‖exteriorAnalyticRho Z‖≤‖exteriorAnalyticRho Z-Z‖+‖Z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (exteriorAnalyticRho Z-Z) Z
    have hd := hf.2.1
    linarith
  refine ⟨hlo,hhi,?_⟩
  exact (exterior_inverse_log_norm (by linarith : 1≤‖exteriorAnalyticRho Z‖)).trans
    (add_le_add_right (Real.log_le_log (by linarith : 0<‖exteriorAnalyticRho Z‖) hhi) _)

end RWZ.LowFrequencyBranchFirst.SeedBasis
