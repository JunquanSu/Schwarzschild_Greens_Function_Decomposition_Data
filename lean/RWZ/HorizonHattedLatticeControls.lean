import RWZ.HorizonHattedLatticeLimits

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_hatted_first_lattice_slope : HasDerivAt horizonHattedFactor (2*(π:ℂ)) (1/2:ℂ) := by
  have h := horizon_hatted_factor_derivative 1
  norm_num at h
  exact h

theorem horizon_hatted_missing_factor_two_rejected :
    ¬HasDerivAt horizonHattedFactor (π:ℂ) (1/2:ℂ) := by
  intro h
  have he := horizon_hatted_first_lattice_slope.unique h
  have hr := congrArg Complex.re he
  norm_num at hr
  linarith [Real.pi_pos]

theorem horizon_hatted_rw_first_source_residue :
    physicalSourceResidue (physicalRWCoeff 6) 1 = 3/(2*Complex.exp 1) := by
  norm_num [physicalSourceResidue,physicalFrobeniusResidue,horizonObstruction,
    physical_rw_first_taylor_coefficient]
  ring

/-- A concrete finite physical pole is enough to disprove literal
point-value substitution. This uses its exact first coefficient, not H8. -/
theorem horizon_hatted_rw_first_lattice_nonzero_somewhere :
    ∃ X : ℝ, horizonHattedLatticeValue (physicalRWExpansion 6) 1 X ≠ 0 := by
  let d := physicalRWExpansion 6
  have hu := (canonical_horizon_unit_state d (1/2:ℂ) (by norm_num)).1
  obtain ⟨X,hX⟩ := (hu.eventually_ne one_ne_zero).exists
  have hH : canonicalHorizon d (1/2:ℂ) X ≠ 0 := by
    intro he
    simp only [he,zero_div] at hX
    exact hX rfl
  have hc : physicalSourceResidue d.w 1 ≠ 0 := by
    change physicalSourceResidue (physicalRWCoeff 6) 1 ≠ 0
    rw [horizon_hatted_rw_first_source_residue]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  refine ⟨X,?_⟩
  rw [horizon_hatted_lattice_value_eq d 1 (by norm_num) X]
  simp only [Nat.cast_one]
  apply mul_ne_zero _ hH
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr pi_ne_zero)) (pow_ne_zero _ (by norm_num))) hc

theorem horizon_hatted_rw_literal_not_extension :
    ¬∀ X : ℝ, horizonHattedFactor (1/2:ℂ)*
      physicalRWCanonicalHorizon 6 (-1/2:ℂ) X = horizonHattedLatticeValue (physicalRWExpansion 6) 1 X := by
  intro he
  obtain ⟨X,hX⟩ := horizon_hatted_rw_first_lattice_nonzero_somewhere
  apply hX
  have hz := horizon_hatted_literal_pole_product (physicalRWExpansion 6) 1 X
  have hz' : horizonHattedFactor (1/2:ℂ)*physicalRWCanonicalHorizon 6 (-1/2:ℂ) X = 0 := by
    change horizonHattedFactor (1/2:ℂ)*canonicalHorizon (physicalRWExpansion 6) (-1/2:ℂ) X = 0
    simpa only [Nat.cast_one,neg_div] using hz
  exact (he X).symm.trans hz'

theorem horizon_hatted_actual_zerilli_origin_limit :
    Tendsto (fun N : ℕ => horizonHattedLatticeValue (physicalZerilliExpansion 2 (by norm_num)) N 0)
      atTop (𝓝 (-1)) := by
  simpa using (horizon_hatted_zerilli_lattice_limits 2 (by norm_num) 0).1

theorem horizon_hatted_actual_zerilli_wrong_sign_rejected :
    ¬Tendsto (fun N : ℕ => horizonHattedLatticeValue (physicalZerilliExpansion 2 (by norm_num)) N 0)
      atTop (𝓝 1) := by
  intro h
  have he := tendsto_nhds_unique horizon_hatted_actual_zerilli_origin_limit h
  norm_num at he

end RWZ
