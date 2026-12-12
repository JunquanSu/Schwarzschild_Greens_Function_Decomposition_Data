import RWZ.ExteriorInverseCompact

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

noncomputable def exteriorRadialQ (p : Parity) (ell : ℕ) (ρ : ℂ) : ℂ :=
  match p with
  | .axial => complexRWPotential (multipoleL ell) ρ
  | .polar => complexZerilliPotential ((multipoleL ell-2)/2) ρ

noncomputable def exteriorPotential (p : Parity) (ell : ℕ) (X : ℂ) : ℂ :=
  exteriorRadialQ p ell (exteriorAnalyticRho X)

noncomputable def exteriorClearedQ (p : Parity) (ell : ℕ) (ρ : ℂ) : ℂ :=
  match p with
  | .axial => (ρ-1)*((multipoleL ell:ℂ)*ρ-3)
  | .polar =>
    let lam : ℂ := ((multipoleL ell-2)/2:ℝ)
    (ρ-1)*(8*lam^2*(lam+1)*ρ^3+12*lam^2*ρ^2+18*lam*ρ+9)/(2*lam*ρ+3)^2

theorem exterior_radial_q_cleared (p : Parity) (ell : ℕ) (ρ : ℂ) :
    exteriorRadialQ p ell ρ = exteriorClearedQ p ell ρ/ρ^4 := by
  cases p with
  | axial => rfl
  | polar => simp only [exteriorRadialQ,exteriorClearedQ,complexZerilliPotential,div_div,mul_comm]

theorem exterior_cleared_q_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (M : ℝ) :
    ContinuousOn (exteriorClearedQ p ell) (exteriorRadialCompact M) := by
  cases p with
  | axial => unfold exteriorClearedQ; fun_prop
  | polar =>
    have hl : 0 < (multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    unfold exteriorClearedQ
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro ρ hρ
      exact pow_ne_zero 2 (exterior_radial_compact_z_excluded hl hρ)

/-- Compactness is used only AFTER deriving the actual compact radial
image and proving the extra Z pole absent from this explicit set. -/
theorem exterior_compact_radial_q_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ exteriorRadialCompact M, ‖exteriorRadialQ p ell ρ‖ ≤ C/‖ρ‖^4 := by
  obtain ⟨ρ0,hρ0,hmax⟩ := (exterior_radial_compact M).exists_isMaxOn
    ⟨0,exterior_radial_compact_zero hM⟩ ((exterior_cleared_q_continuous p ell hell M).norm)
  refine ⟨‖exteriorClearedQ p ell ρ0‖+1,by positivity,?_⟩
  intro ρ hρ
  rw [exterior_radial_q_cleared,norm_div,norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (hmax hρ).trans (le_add_of_nonneg_right (by norm_num))

theorem exterior_analytic_z_denominator {lam : ℝ} (hlam : 1 ≤ lam) (X : ℂ)
    (hX : X ∈ exteriorAnalyticDomain) : 2*(lam:ℂ)*exteriorAnalyticRho X+3 ≠ 0 := by
  rcases hX with hr|hf
  · rw [exterior_analytic_rho_right X hr]
    have hl : 0 < lam := by linarith
    apply exterior_radial_compact_z_excluded hl (M := ‖exteriorComplexRho X‖)
    constructor
    · simp
    · change 1 ≤ ‖(exteriorComplexRho X-1)*Complex.exp (exteriorComplexRho X)‖
      rw [exterior_complex_exp_inverse X hr,Complex.norm_exp]
      exact (Real.one_lt_exp_iff.mpr hr).le
  · rw [exterior_analytic_rho_far X hf]
    exact exterior_far_z_denominator hlam hf

theorem exterior_potential_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    AnalyticOnNhd ℂ (exteriorPotential p ell) exteriorAnalyticDomain := by
  apply DifferentiableOn.analyticOnNhd _ exterior_analytic_domain_open
  intro X hX
  have hr := (exterior_analytic_rho_holomorphic X hX).differentiableAt
  have hn := exterior_slit_rho_ne_zero (exterior_analytic_inverse X hX).1
  apply DifferentiableAt.differentiableWithinAt
  cases p with
  | axial =>
    change DifferentiableAt ℂ (fun Y => (exteriorAnalyticRho Y-1)*
      ((multipoleL ell:ℂ)*exteriorAnalyticRho Y-3)/(exteriorAnalyticRho Y)^4) X
    exact ((hr.sub_const 1).mul ((hr.const_mul (multipoleL ell:ℂ)).sub_const 3)).div
      (hr.pow 4) (pow_ne_zero 4 hn)
  | polar =>
    have hl : 1 ≤ (multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    have hd := exterior_analytic_z_denominator hl X hX
    change DifferentiableAt ℂ (fun Y => complexZerilliPotential ((multipoleL ell-2)/2) (exteriorAnalyticRho Y)) X
    unfold complexZerilliPotential
    apply DifferentiableAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (pow_ne_zero 4 hn) (pow_ne_zero 2 hd)

theorem exterior_potential_far (p : Parity) (ell : ℕ) (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    exteriorPotential p ell X = exteriorFarPotential p ell X := by
  rw [exteriorPotential,exterior_analytic_rho_far X hX]
  cases p <;> rfl

theorem exterior_potential_real (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (x : ℝ) (hx : 0 < x) : exteriorPotential p ell (x:ℂ) = (physicalPotential p ell x:ℂ) := by
  rw [exteriorPotential,exterior_analytic_rho_right (x:ℂ) hx,exterior_complex_real]
  cases p with
  | axial => exact complex_rw_real_exterior _ x
  | polar =>
    have hl : 0 < (multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    exact complex_zerilli_real_exterior _ x hl

end RWZ
