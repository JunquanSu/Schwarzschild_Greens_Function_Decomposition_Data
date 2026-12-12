import RWZ.NIADensity

namespace RWZ
open Real Complex Set Filter GreenKernel
open scoped Topology ComplexConjugate

/-- Reality gives a literal real-number density for the ACTUAL source
quotient and paper's RIGHT-minus-LEFT / (2pi i) convention. -/
theorem nia_density_real_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (hreg : HorizonNonresonant (-(ν:ℂ)))
    (hW : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0) (X Y : ℝ) :
    niaGreenJump p ell hell ν X Y/(2*(Real.pi:ℂ)*Complex.I)=(niaRealDensity p ell hell ν X Y:ℂ) := by
  have hr (Z : ℝ) : (((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Z).re:ℂ)=
      (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Z := by
    have hc := (nia_density_horizon_real p ell hell (-ν) Z).1
    rw [Complex.ofReal_neg] at hc
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hc
      simp only [Complex.conj_im] at hi
      simp only [Complex.ofReal_im]
      linarith
  rw [nia_density_normW_discontinuity p ell hell hν hreg hW X Y]
  unfold niaRealDensity
  push_cast
  rw [hr X,hr Y]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero,
    norm_ne_zero_iff.mpr hW]
  ring

theorem nia_density_jump_pure_imaginary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (hreg : HorizonNonresonant (-(ν:ℂ)))
    (hW : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0) (X Y : ℝ) :
    conj (niaGreenJump p ell hell ν X Y)= -niaGreenJump p ell hell ν X Y := by
  have he := nia_density_real_formula p ell hell hν hreg hW X Y
  have hden : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hj := (div_eq_iff hden).mp he
  rw [hj]
  simp only [map_mul,Complex.conj_ofReal,map_ofNat,Complex.conj_I]
  ring

theorem nia_density_jump_reciprocity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (ν X Y : ℝ) : niaGreenJump p ell hell ν X Y=niaGreenJump p ell hell ν Y X := by
  unfold niaGreenJump
  rw [ContinuedUP.green_reciprocity p ell hell 1 (-(ν:ℂ)) X Y,
    ContinuedUP.green_reciprocity p ell hell (-1) (-(ν:ℂ)) X Y]

theorem nia_density_real_reciprocity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (ν X Y : ℝ) : niaRealDensity p ell hell ν X Y=niaRealDensity p ell hell ν Y X := by
  unfold niaRealDensity
  ring

/-- Source+1 for EACH actual bank, at an EXPLICIT lower fullW!=0.
The nonzero left full W is derived by actual conjugacy, not assumed twice. -/
theorem nia_density_source_banks (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (_hreg : HorizonNonresonant (-(ν:ℂ)))
    (hW : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0) (Y : ℝ) :
    (derivWithin (fun X => ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y) (Ici Y) Y-
      derivWithin (fun X => ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y) (Iic Y) Y=1) ∧
    (derivWithin (fun X => ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y) (Ici Y) Y-
      derivWithin (fun X => ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y) (Iic Y) Y=1) :=
  ⟨ContinuedUP.green_source_jump p ell hell 1 (-(ν:ℂ)) hW Y,
    ContinuedUP.green_source_jump p ell hell (-1) (-(ν:ℂ))
      ((nia_density_fullW_nonzero_banks p ell hell hν).mp hW) Y⟩

/-- Exact actual norm factorization. Any later L1 consumer must supply a
REAL lower full-W/inverse-incidence bound; upper column bounds alone do not. -/
theorem nia_density_norm_exact (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (hreg : HorizonNonresonant (-(ν:ℂ)))
    (hW : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0) (X Y : ℝ) :
    ‖niaGreenJump p ell hell ν X Y‖=
      2*ν*|niaStrengthReal p ell ν| *
        ‖(ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X‖*
        ‖(ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Y‖/
        ‖ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))‖^2 := by
  rw [nia_density_normW_discontinuity p ell hell hν hreg hW X Y]
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν,abs_pow,abs_norm]

end RWZ
