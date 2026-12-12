import RWZ.RightReflectedArcRows

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

theorem right_reflected_arc_horizon_factors (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (hs : s ≠ 0) (a : ℝ) :
    RightJost.horizonValue p ell hell s a = Complex.exp (s*(a:ℂ))*rightReflectedArcH0 p ell hell s a ∧
    deriv (RightJost.horizonValue p ell hell s) a = s*Complex.exp (s*(a:ℂ))*rightReflectedArcH1 p ell hell s a := by
  constructor <;> simp only [rightReflectedArcH0,rightReflectedArcH1] <;> field_simp

/-- Exact actual A at any positive anchor, with the exponential cancelled. -/
theorem right_reflected_arc_A_identity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a : ℝ) (ha : 0 < a) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (s : ℂ) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    RightJost.connectionA p ell hell σ s =
      (rightReflectedArcH0 p ell hell s a*rightReflectedArcV1 p ell σ s a+
        rightReflectedArcH1 p ell hell s a*rightDirectArcEnvelope p ell σ s a)/2 := by
  rw [RightJost.connectionA_at p ell hell hσ hs hd ha,
    (right_reflected_arc_horizon_factors p ell hell s hs a).1,
    (right_reflected_arc_horizon_factors p ell hell s hs a).2,
    right_direct_arc_value_factor,right_reflected_arc_first_factor p ell hell a ha σ hσ s hs hd]
  unfold RWZ.wronskian
  rw [show Complex.exp (-s*(a:ℂ))=(Complex.exp (s*(a:ℂ)))⁻¹ by simp [neg_mul,Complex.exp_neg]]
  field_simp [hs,Complex.exp_ne_zero]
  <;> ring

/-- Exact B retains its actual exp(2sa) growth at the chosen anchor. -/
theorem right_reflected_arc_B_identity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a : ℝ) (ha : 0 < a) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (s : ℂ) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    RightJost.connectionB p ell hell σ s = -(1/2:ℂ)*Complex.exp (2*s*(a:ℂ))*
      (rightDirectArcEnvelope p ell (-σ) (-s) a*rightReflectedArcH1 p ell hell s a-
        rightReflectedArcV1 p ell (-σ) (-s) a*rightReflectedArcH0 p ell hell s a) := by
  have hdm : 0 ≤ (damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  rw [RightJost.connectionB_at p ell hell hσ hs hd ha,
    (right_reflected_arc_horizon_factors p ell hell s hs a).1,
    (right_reflected_arc_horizon_factors p ell hell s hs a).2,
    right_direct_arc_value_factor,right_reflected_arc_first_factor p ell hell a ha (-σ)
      (RightJost.opposite_direction hσ) (-s) (neg_ne_zero.mpr hs) hdm]
  simp only [neg_neg]
  have he : Complex.exp (2*s*(a:ℂ))=Complex.exp (s*(a:ℂ))*Complex.exp (s*(a:ℂ)) := by
    rw [←Complex.exp_add]; congr 1; ring
  rw [he]
  unfold RWZ.wronskian
  field_simp [hs]
  <;> ring

theorem right_reflected_arc_unit_product_error (f g : ℂ) (R C D B : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hf : ‖f-1‖ ≤ C/R) (hg : ‖g-1‖ ≤ D/R) (hb : ‖g‖ ≤ B) :
    ‖f*g-1‖ ≤ (C*B+D)/R := by
  rw [show f*g-1=(f-1)*g+(g-1) by ring]
  calc
    _ ≤ ‖f-1‖*‖g‖+‖g-1‖ := by simpa only [norm_mul] using norm_add_le ((f-1)*g) (g-1)
    _ ≤ (C/R)*B+D/R := add_le_add (mul_le_mul hf hb (norm_nonneg _) (div_nonneg hC hR.le)) hg
    _ = _ := by ring

theorem right_reflected_arc_unit_norm (z : ℂ) : ‖z‖ ≤ ‖z-1‖+1 := by
  have h := norm_add_le (z-1) (1:ℂ)
  simpa only [sub_add_cancel,norm_one] using h

end RWZ
