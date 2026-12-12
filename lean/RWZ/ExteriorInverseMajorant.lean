import RWZ.ExteriorInversePotential

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

theorem exterior_quadratic_compact_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ ρ : ℂ, ‖ρ‖ ≤ M → ‖lambertQuadratic ρ‖ ≤ A := by
  obtain ⟨ρ0,hρ0,hmax⟩ := (isCompact_closedBall (0:ℂ) M).exists_isMaxOn
    ⟨0,by simpa using hM⟩ lambert_quadratic_continuous.norm.continuousOn
  refine ⟨‖lambertQuadratic ρ0‖+1,by positivity,?_⟩
  intro ρ hρ
  exact (hmax (by simpa using hρ)).trans (le_add_of_nonneg_right (by norm_num))

theorem exterior_exp_one_add_ne_zero {X : ℂ} (hX : 0 < X.re) : 1+Complex.exp X ≠ 0 := by
  intro he
  have heq : Complex.exp X = -1 := by linear_combination he
  have hn := congrArg norm heq
  simp only [Complex.norm_exp,norm_neg,norm_one] at hn
  have hh := Real.one_lt_exp_iff.mpr hX
  linarith

/-- The actual quadratic critical identity supplies the singularity
majorant on the WHOLE finite vertical region, after actual compactness
and actual Zerilli pole exclusion. No inverse bound is assumed. -/
theorem exterior_physical_compact_majorant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℂ, 0 < X.re → X.re ≤ 1 → |X.im| ≤ B →
      ‖exteriorPotential p ell X‖ ≤ D/‖1+Complex.exp X‖^2 := by
  obtain ⟨M,hM,himage⟩ := exterior_inverse_compact_image B hB
  obtain ⟨C,hC,hq⟩ := exterior_compact_radial_q_bound p ell hell M hM.le
  obtain ⟨A,hA,hquad⟩ := exterior_quadratic_compact_bound hM.le
  refine ⟨C*A^2,mul_pos hC (sq_pos_of_pos hA),?_⟩
  intro X hXp hX1 hXi
  let ρ := exteriorComplexRho X
  have hρM : ‖ρ‖ ≤ M := himage X hXp hX1 hXi
  have hρK : ρ ∈ exteriorRadialCompact M := by
    constructor
    · simpa using hρM
    · change 1 ≤ ‖(exteriorComplexRho X-1)*Complex.exp (exteriorComplexRho X)‖
      rw [exterior_complex_exp_inverse X hXp,Complex.norm_exp]
      exact (Real.one_lt_exp_iff.mpr hXp).le
  have hex : (ρ-1)*Complex.exp ρ = Complex.exp X := exterior_complex_exp_inverse X hXp
  have hinv : (1-ρ)*Complex.exp ρ = -Complex.exp X := by
    calc
      _ = -((ρ-1)*Complex.exp ρ) := by ring
      _ = _ := by rw [hex]
  have hcrit : ρ^2*lambertQuadratic ρ = 1+Complex.exp X := by
    have hh := lambert_quadratic_identity ρ
    rw [hinv] at hh
    simpa only [sub_neg_eq_add] using hh
  have hnorm : ‖ρ‖^2*‖lambertQuadratic ρ‖ = ‖1+Complex.exp X‖ := by
    simpa only [norm_mul,norm_pow] using congrArg norm hcrit
  have hup : ‖1+Complex.exp X‖ ≤ ‖ρ‖^2*A := by
    rw [←hnorm]
    exact mul_le_mul_of_nonneg_left (hquad ρ hρM) (sq_nonneg _)
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr (exterior_slit_rho_ne_zero (exterior_complex_inverse X hXp).1)
  have hu : 0 < ‖1+Complex.exp X‖ := norm_pos_iff.mpr (exterior_exp_one_add_ne_zero hXp)
  change ‖exteriorRadialQ p ell (exteriorAnalyticRho X)‖ ≤ _
  rw [exterior_analytic_rho_right X hXp]
  apply (hq ρ hρK).trans
  apply (div_le_div_iff₀ (pow_pos hn 4) (sq_pos_of_pos hu)).mpr
  calc
    _ ≤ C*(‖ρ‖^2*A)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hup 2) hC.le
    _ = _ := by ring

end RWZ
