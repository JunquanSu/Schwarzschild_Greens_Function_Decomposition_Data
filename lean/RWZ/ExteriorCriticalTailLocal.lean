import RWZ.ExteriorCriticalTailRadial

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem exterior_critical_tail_local_norm {Q w : ℂ} {C : ℝ}
    (hw : w ≠ 0) (hC : 0 ≤ C) (hr1 : ‖w‖ ≤ 1)
    (hb : ‖w‖*Real.sqrt ‖w‖*‖Q-3/(4*w^2)‖ ≤ C) :
    ‖Q‖ ≤ (C+3/4)/‖w‖^2 := by
  let r := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr hw
  have hsq : (Real.sqrt r)^2 = r := Real.sq_sqrt hr.le
  have hrem : r^2*‖Q-3/(4*w^2)‖ ≤ C := by
    calc
      _ = r*(Real.sqrt r)^2*‖Q-3/(4*w^2)‖ := by rw [hsq]; ring
      _ = (r*Real.sqrt r*‖Q-3/(4*w^2)‖)*Real.sqrt r := by ring
      _ ≤ C*Real.sqrt r := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
      _ ≤ C := mul_le_of_le_one_right hC (Real.sqrt_le_one.mpr hr1)
  have hlead : r^2*‖(3:ℂ)/(4*w^2)‖ = (3/4:ℝ) := by
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    dsimp [r]
    field_simp [norm_ne_zero_iff.mpr hw]
    ring
  have ht : ‖Q‖ ≤ ‖Q-3/(4*w^2)‖+‖(3:ℂ)/(4*w^2)‖ := by
    have ht := norm_add_le (Q-(3:ℂ)/(4*w^2)) ((3:ℂ)/(4*w^2))
    have he : (Q-(3:ℂ)/(4*w^2))+(3:ℂ)/(4*w^2) = Q := by ring
    rw [he] at ht
    exact ht
  have hmult := mul_le_mul_of_nonneg_left ht (sq_nonneg r)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  nlinarith only [hmult,hrem,hlead]

noncomputable def exteriorCriticalTailLocalConstant (ell : ℕ) : ℝ :=
  4*(|multipoleL ell+3|+|multipoleL ell|+123)+30+3/4

theorem exterior_critical_tail_local_constant_positive (ell : ℕ) :
    0 < exteriorCriticalTailLocalConstant ell := by
  unfold exteriorCriticalTailLocalConstant
  positivity

/-- Actual RW near-critical inverse-square bound on the whole physical
right-halfplane neighborhood, not only one approach line. -/
theorem exterior_critical_tail_actual_local :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : ℂ, 0 < X.re →
      ‖X-criticalExteriorDomainPoint‖ < ε → ∀ ell : ℕ,
        ‖exteriorPotential .axial ell X‖ ≤
          exteriorCriticalTailLocalConstant ell/‖X-criticalExteriorDomainPoint‖^2 := by
  obtain ⟨ε,hε,hbound⟩ := critical_exterior_domain_rw_unscaled_uniform
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro X hX hnorm ell
  have hb := hbound X hX (hnorm.trans_le (min_le_left _ _)) ell
  exact exterior_critical_tail_local_norm (critical_exterior_domain_offset_ne_zero X hX)
    (by positivity) (hnorm.trans_le (min_le_right _ _)).le hb

end RWZ
