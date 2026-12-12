import RWZ.ExteriorInverseAnalytic
import RWZ.PhysicalHorizon

namespace RWZ
open Complex Set Metric Filter
open scoped Topology

noncomputable def exteriorFarPotential (p : Parity) (ell : ℕ) (X : ℂ) : ℂ :=
  match p with
  | .axial => complexRWPotential (multipoleL ell) (exteriorFarRho X)
  | .polar => complexZerilliPotential ((multipoleL ell-2)/2) (exteriorFarRho X)

theorem exterior_far_rho_ne_zero {X : ℂ} (hX : X ∈ exteriorFarDomain) : exteriorFarRho X ≠ 0 := by
  apply norm_pos_iff.mp
  have hb := (exterior_far_inverse X hX).2.2.2
  linarith [hX.1]

theorem exterior_far_z_denominator {lam : ℝ} (hlam : 1 ≤ lam) {X : ℂ}
    (hX : X ∈ exteriorFarDomain) : 2*(lam:ℂ)*exteriorFarRho X+3 ≠ 0 := by
  intro he
  have hl : 0 < lam := by linarith
  have heq : 2*(lam:ℂ)*exteriorFarRho X = -3 := by linear_combination he
  have hn := congrArg norm heq
  simp only [norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,norm_neg] at hn
  have hb := (exterior_far_inverse X hX).2.2.2
  have hh := mul_le_mul_of_nonneg_right hlam (norm_nonneg (exteriorFarRho X))
  linarith [hX.1]

theorem exterior_far_potential_real (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (x : ℝ) (hx : (x:ℂ) ∈ exteriorFarDomain) :
    exteriorFarPotential p ell (x:ℂ) = (physicalPotential p ell x:ℂ) := by
  cases p with
  | axial =>
    unfold exteriorFarPotential physicalPotential
    rw [exterior_far_real x hx]
    exact complex_rw_real_exterior _ x
  | polar =>
    have hl : 0 < (multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    unfold exteriorFarPotential physicalPotential
    rw [exterior_far_real x hx]
    exact complex_zerilli_real_exterior _ x hl

theorem exterior_far_potential_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    AnalyticOnNhd ℂ (exteriorFarPotential p ell) exteriorFarDomain := by
  apply DifferentiableOn.analyticOnNhd _ exterior_far_domain_open
  intro X hX
  have hr := (exterior_far_derivative X hX).differentiableAt
  have hn := exterior_far_rho_ne_zero hX
  apply DifferentiableAt.differentiableWithinAt
  cases p with
  | axial =>
    change DifferentiableAt ℂ (fun Y => (exteriorFarRho Y-1)*
      ((multipoleL ell:ℂ)*exteriorFarRho Y-3)/(exteriorFarRho Y)^4) X
    exact ((hr.sub_const 1).mul ((hr.const_mul (multipoleL ell:ℂ)).sub_const 3)).div
      (hr.pow 4) (pow_ne_zero 4 hn)
  | polar =>
    have hl : 1 ≤ (multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    have hd := exterior_far_z_denominator hl hX
    change DifferentiableAt ℂ (fun Y => complexZerilliPotential ((multipoleL ell-2)/2) (exteriorFarRho Y)) X
    unfold complexZerilliPotential
    apply DifferentiableAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (pow_ne_zero 4 hn) (pow_ne_zero 2 hd)

/-- Actual TWO physical rational potentials on the constructed complex
exterior branch; no inverse or tail estimate is an input. -/
theorem exterior_far_physical_tail (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ X ∈ exteriorFarDomain, ‖exteriorFarPotential p ell X‖ ≤ C/‖X‖^2 := by
  cases p with
  | axial =>
    exact ⟨8*(|multipoleL ell|+3),by positivity,fun X hX => exterior_far_rw_tail _ X hX⟩
  | polar =>
    let lam := (multipoleL ell-2)/2
    have hl : 1 ≤ lam := by have hh := multipole_L_bound ell hell; dsimp [lam]; linarith
    have hp : 0 < lam := by linarith
    refine ⟨8*exteriorZTailCoefficient lam/lam^2,?_,?_⟩
    · dsimp [exteriorZTailCoefficient]
      positivity
    · intro X hX
      simpa only [div_div] using exterior_far_z_tail hl X hX

end RWZ
