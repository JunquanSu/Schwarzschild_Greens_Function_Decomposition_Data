import RWZ.RightJostBasis
import RWZ.GoodCircles

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

noncomputable def rightDirectArcEnvelope (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  envelope (rayPotential p ell X σ) (damping s σ) 0

noncomputable def rightDirectArcMass (p : Parity) (ell : ℕ) (X : ℝ) : ℝ :=
  mass (rayPotential p ell X 1)+mass (rayPotential p ell X (-1))

theorem right_direct_arc_mass_nonnegative (p : Parity) (ell : ℕ) (X : ℝ) :
    0 ≤ rightDirectArcMass p ell X := add_nonneg (mass_nonneg _) (mass_nonneg _)

theorem right_direct_arc_mass_bound (p : Parity) (ell : ℕ) (X : ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : mass (rayPotential p ell X σ) ≤ rightDirectArcMass p ell X := by
  rcases hσ with rfl|rfl <;> unfold rightDirectArcMass <;> linarith [mass_nonneg (rayPotential p ell X 1),mass_nonneg (rayPotential p ell X (-1))]

theorem right_direct_arc_value_factor (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) :
    RightJost.value p ell σ s X = Complex.exp (-s*(X:ℂ))*rightDirectArcEnvelope p ell σ s X := by
  simp only [RightJost.value,spatialJost,base_potential_real,rightDirectArcEnvelope]

/-- Actual fixed-X full-ray mass supplies both bank bounds for every shifted
circle, using R_j>=1/8. No small-X or desired envelope premise is present. -/
theorem right_direct_arc_envelope_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : 0 < X) :
    ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧ ∀ j : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius j →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ (damping s σ).re →
        ‖rightDirectArcEnvelope p ell σ s X‖ ≤ B ∧
        ‖rightDirectArcEnvelope p ell σ s X-1‖ ≤ K/goodRadius j := by
  let M := rightDirectArcMass p ell X
  let B := Real.exp (8*M)
  have hM : 0 ≤ M := right_direct_arc_mass_nonnegative p ell X
  refine ⟨B,B*M,Real.exp_pos _,by positivity,?_⟩
  intro j s hs σ hσ hd
  have hR : 0 < goodRadius j := good_radius_positive j
  have hs0 : s ≠ 0 := by intro he; rw [he,norm_zero] at hs; linarith
  have hz0 := damping_ne_zero hs0 hσ
  have hi := ray_potential_integrable p ell hell hX hσ
  have hc := ray_potential_continuous p ell hell hX σ
  have hm : mass (rayPotential p ell X σ) ≤ M := right_direct_arc_mass_bound p ell X hσ
  have hInv : (1:ℝ)/goodRadius j ≤ 8 := (div_le_iff₀ hR).mpr (by unfold goodRadius; nlinarith [Nat.cast_nonneg (α := ℝ) j])
  have hcost : mass (rayPotential p ell X σ)/‖damping s σ‖ ≤ 8*M := by
    rw [damping_norm s hσ,hs]
    calc
      _ ≤ M/goodRadius j := div_le_div_of_nonneg_right hm hR.le
      _ = M*(1/goodRadius j) := by ring
      _ ≤ M*8 := mul_le_mul_of_nonneg_left hInv hM
      _ = _ := by ring
  have he : Real.exp (mass (rayPotential p ell X σ)/‖damping s σ‖) ≤ B := Real.exp_le_exp.mpr hcost
  constructor
  · exact (envelope_uniform_bound hd hz0 hi hc 0).trans he
  · apply (envelope_error hd hz0 hi hc 0).trans
    rw [damping_norm s hσ,hs]
    have heR : Real.exp (mass (rayPotential p ell X σ)/goodRadius j) ≤ B := by
      simpa only [damping_norm s hσ,hs] using he
    calc
      _ ≤ (B/goodRadius j)*M := mul_le_mul
        (div_le_div_of_nonneg_right heR hR.le) ((partial_le hi 0).trans hm)
        (partial_nonneg _ _) (by positivity)
      _ = _ := by ring

end RWZ
