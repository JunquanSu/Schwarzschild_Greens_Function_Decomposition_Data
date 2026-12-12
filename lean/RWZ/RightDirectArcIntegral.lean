import RWZ.RightDirectArcDensity

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

/-- Both closed bank arcs include a valid zero-damping limit at the cut;
they are not asserted to have the same value there. -/
theorem right_direct_arc_half_damping {η : ℝ} (hη : η = 1 ∨ η = -1) (j : ℕ) :
    (∀ θ ∈ Icc (0:ℝ) (Real.pi/2), 0 ≤ (damping (rightDirectArcS η j θ) 1).re) ∧
    (∀ θ ∈ Icc (Real.pi/2) Real.pi, 0 ≤ (damping (rightDirectArcS η j θ) (-1)).re) := by
  constructor
  · intro θ hθ
    rw [rightDirectArcS,right_direct_arc_damping_re,right_direct_arc_k_real hη,one_mul]
    exact mul_nonneg (good_radius_positive j).le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,pi_pos],hθ.2⟩)
  · intro θ hθ
    rw [rightDirectArcS,right_direct_arc_damping_re,right_direct_arc_k_real hη]
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (show θ ≤ Real.pi+Real.pi/2 by linarith [hθ.2,pi_pos])
    have hp := mul_nonpos_of_nonneg_of_nonpos (good_radius_positive j).le hc
    linarith

/-- Piecewise continuity gives an actual integrable semicircle. On the
second Ioc half the bank cut is excluded, so no equality of bank values is
required. The assigned point itself is treated separately below. -/
theorem right_direct_arc_density_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) {η : ℝ} (hη : η = 1 ∨ η = -1)
    (j : ℕ) (T : ℝ) : IntervalIntegrable (rightDirectArcDensity p ell η j T X Y) volume 0 Real.pi := by
  have hd := right_direct_arc_half_damping hη j
  have hc0 := right_direct_arc_branch_continuous p ell hell X Y hX hY η j T (Or.inl rfl)
    (Icc 0 (Real.pi/2)) hd.1
  have hc1 := right_direct_arc_branch_continuous p ell hell X Y hX hY η j T (Or.inr rfl)
    (Icc (Real.pi/2) Real.pi) hd.2
  have h0c : (0:ℝ) ≤ Real.pi/2 := by positivity
  have hcπ : Real.pi/2 ≤ Real.pi := by linarith [pi_pos]
  have hi0 : IntervalIntegrable (rightDirectArcDensity p ell η j T X Y) volume 0 (Real.pi/2) := by
    apply (hc0.intervalIntegrable_of_Icc h0c).congr
    rw [uIoc_of_le h0c]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    unfold rightDirectArcDensity
    rw [right_direct_arc_bank_left hη j ⟨hθ.1.le,hθ.2⟩]
  have hi1 : IntervalIntegrable (rightDirectArcDensity p ell η j T X Y) volume (Real.pi/2) Real.pi := by
    apply (hc1.intervalIntegrable_of_Icc hcπ).congr
    rw [uIoc_of_le hcπ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    unfold rightDirectArcDensity
    rw [right_direct_arc_bank_right hη j hθ]
  exact hi0.trans hi1

theorem right_direct_arc_cut_ae : ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi/2 := by
  simp [ae_iff]

/-- Changing the assigned imaginary-cut point cannot change an arc integral. -/
theorem right_direct_arc_cut_assignment (f : ℝ → ℂ) (a : ℂ) :
    (∫ θ in (0:ℝ)..Real.pi, Function.update f (Real.pi/2) a θ) = ∫ θ in (0:ℝ)..Real.pi, f θ := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [right_direct_arc_cut_ae] with θ hθ
  intro _
  exact Function.update_of_ne hθ a f

theorem right_direct_arc_cut_integrable (f : ℝ → ℂ) (a : ℂ)
    (hf : IntervalIntegrable f volume 0 Real.pi) :
    IntervalIntegrable (Function.update f (Real.pi/2) a) volume 0 Real.pi := by
  apply hf.congr
  filter_upwards [ae_restrict_of_ae (right_direct_arc_cut_ae)] with θ hθ
  exact (Function.update_of_ne hθ a f).symm

end RWZ
