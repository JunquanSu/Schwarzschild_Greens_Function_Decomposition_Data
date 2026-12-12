import RWZ.HorizonHattedLattice

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_hatted_multiplier_error (w : ℕ → ℂ) (N : ℕ) (κ : ℂ) :
    ‖2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue w N-2*(π:ℂ)*κ‖ =
      2*π*‖physicalSourceResidue w N-(-1:ℂ)^N*κ‖ := by
  have hp : (-1:ℂ)^N*(-1:ℂ)^N = 1 := by rw [←mul_pow]; simp
  have he : 2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue w N-2*(π:ℂ)*κ =
      (2*(π:ℂ)*(-1:ℂ)^N)*(physicalSourceResidue w N-(-1:ℂ)^N*κ) := by
    linear_combination (2*(π:ℂ)*κ)*hp
  rw [he,norm_mul]
  simp [norm_mul,Real.norm_of_nonneg pi_pos.le]

theorem horizon_hatted_unit_value_eq (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ) :
    canonicalHorizon d s X/Complex.exp (s*(X:ℂ)) = horizonLeftINEnvelope d s X := by
  unfold horizonLeftINEnvelope
  rw [show -s*(X:ℂ) = -(s*(X:ℂ)) by ring,Complex.exp_neg]
  ring

private theorem hatted_inverse_mass_bound (V : ℝ → ℝ) {s : ℂ} (hs : s ≠ 0)
    (hQ : 4*potentialMass V ≤ ‖s‖) : (1-potentialMass V/‖s‖)⁻¹ ≤ 2 := by
  have hR := norm_pos_iff.mpr hs
  have hq : potentialMass V/‖s‖ ≤ 1/4 := (div_le_iff₀ hR).mpr (by linarith)
  have hh : (1/2:ℝ) ≤ 1-potentialMass V/‖s‖ := by linarith
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hh
  simpa [one_div] using hi

theorem horizon_hatted_unit_derivative_error (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (hQ : 4*potentialMass d.V ≤ ‖s‖) (X : ℝ) :
    ‖deriv (canonicalHorizon d s) X/(s*Complex.exp (s*(X:ℂ)))-1‖ ≤ 4*potentialMass d.V/‖s‖ := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hmass := horizon_left_mass_domain d.V hs hQ
  rw [canonical_horizon_volterra d hVi s hs hmass]
  apply (complex_horizon_in_derivative_error hs.le hs0 hVi hmass d.continuous X).trans
  have hQ0 : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have hi := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hatted_inverse_mass_bound d.V hs0 hQ) (norm_nonneg s)) hQ0
  have hh := mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤2)
  convert hh using 1 <;> ring

private theorem hatted_unit_product_error {a e σ : ℂ} {D E : ℝ}
    (hD : 0 ≤ D) (hσ : ‖σ‖ = 1) (ha : ‖a-σ‖ ≤ D)
    (he : ‖e-1‖ ≤ E) (hen : ‖e‖ ≤ 2) : ‖a*e-σ‖ ≤ 2*D+E := by
  calc
    _ = ‖(a-σ)*e+σ*(e-1)‖ := by congr 1; ring
    _ ≤ ‖a-σ‖*‖e‖+‖σ‖*‖e-1‖ := by simpa only [norm_mul] using norm_add_le ((a-σ)*e) (σ*(e-1))
    _ ≤ D*2+E := by rw [hσ,one_mul]; exact add_le_add (mul_le_mul ha hen (norm_nonneg _) hD) he
    _ = _ := by ring

/-- The two actual regularized lattice rows. Every solution/error bound
used below is derived from the canonical physical family. -/
theorem horizon_hatted_lattice_unit_error (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (N : ℕ) (hN : 0 < N) (hQ : 4*potentialMass d.V ≤ (N:ℝ)/2)
    (σ : ℂ) (hσ : ‖σ‖ = 1) (D : ℝ) (hD : 0 ≤ D)
    (ha : ‖2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue d.w N-σ‖ ≤ D) (X : ℝ) :
    ‖horizonHattedLatticeValue d N X/Complex.exp (((N:ℂ)/2)*(X:ℂ))-σ‖ ≤
        2*D+8*potentialMass d.V/(N:ℝ) ∧
      ‖horizonHattedLatticeDerivative d N X/(((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*(X:ℂ)))-σ‖ ≤
        2*D+8*potentialMass d.V/(N:ℝ) := by
  let s : ℂ := (N:ℂ)/2
  have hsp : 0 < s.re := by dsimp [s]; simp; exact_mod_cast hN
  have hn : ‖s‖ = (N:ℝ)/2 := by simp [s,norm_div]
  have hQ' : 4*potentialMass d.V ≤ ‖s‖ := by rwa [hn]
  have hV0 : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have hR : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; simp [h] at hsp)
  have h8 : 4*potentialMass d.V/‖s‖ = 8*potentialMass d.V/(N:ℝ) := by rw [hn]; ring
  have hv := horizon_left_in_envelope_error d hVi hsp hQ' X
  rw [←horizon_hatted_unit_value_eq d s X] at hv
  have hv' : ‖canonicalHorizon d s X/Complex.exp (s*(X:ℂ))-1‖ ≤ 8*potentialMass d.V/(N:ℝ) := by
    apply hv.trans
    rw [←h8]
    exact div_le_div_of_nonneg_right (by linarith) hR.le
  have hvn : ‖canonicalHorizon d s X/Complex.exp (s*(X:ℂ))‖ ≤ 2 := by
    rw [horizon_hatted_unit_value_eq]
    exact (horizon_left_in_envelope_norm d hVi hsp hQ' X).2
  have hp := horizon_hatted_unit_derivative_error d hVi hsp hQ' X
  have hpn : ‖deriv (canonicalHorizon d s) X/(s*Complex.exp (s*(X:ℂ)))‖ ≤ 2 := by
    have hh := norm_sub_norm_le (deriv (canonicalHorizon d s) X/(s*Complex.exp (s*(X:ℂ)))) (1:ℂ)
    rw [norm_one] at hh
    have hsmall : 4*potentialMass d.V/‖s‖ ≤ 1 := (div_le_one hR).mpr hQ'
    linarith
  rw [h8] at hp
  constructor
  · rw [horizon_hatted_lattice_value_eq d N hN X,mul_div_assoc]
    exact hatted_unit_product_error hD hσ ha hv' hvn
  · rw [horizon_hatted_lattice_derivative_eq d N hN X,mul_div_assoc]
    exact hatted_unit_product_error hD hσ ha hp hpn

end RWZ
