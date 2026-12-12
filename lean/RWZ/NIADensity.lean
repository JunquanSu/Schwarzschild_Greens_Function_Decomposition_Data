import RWZ.NIADensityBanks

namespace RWZ
open Real Complex Set Filter GreenKernel
open scoped Topology ComplexConjugate

noncomputable def niaGreenJump (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (ν X Y : ℝ) : ℂ :=
  ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y-
    ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y

/-- Actual W_L=conj W_R, from actual canonical reality and BOTH actual
continued-UP state rows. No lower denominator nonvanishing is inferred. -/
theorem nia_density_fullW_conjugate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) :
    ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ))=
      conj (ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))) := by
  rw [ContinuedUP.fullW_at p ell hell (-1) (-(ν:ℂ)) 0,
    ContinuedUP.fullW_at p ell hell 1 (-(ν:ℂ)) 0]
  have hh := nia_density_horizon_real p ell hell (-ν) 0
  have hu := nia_density_real_up_banks p ell hell hν 0
  rw [Complex.ofReal_neg] at hh
  rw [hu.1,hu.2]
  simp only [wronskian,map_sub,map_mul,hh.1,hh.2]

theorem nia_density_fullW_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) :
    ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))*ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ)) =
      ((‖ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))‖^2:ℝ):ℂ) := by
  rw [nia_density_fullW_conjugate p ell hell hν,Complex.mul_conj']
  push_cast
  rfl

theorem nia_density_fullW_nonzero_banks (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) :
    ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0 ↔
      ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ)) ≠ 0 := by
  rw [nia_density_fullW_conjugate p ell hell hν]
  simp

/-- Full ACTUAL source quotient, RIGHT-minus-LEFT. Physical lower-bank
interpretation requires explicit horizon regularity and nonzero full W.
The finite AS/lattice assigned values are not used as boundary limits. -/
theorem nia_density_actual_discontinuity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (_hreg : HorizonNonresonant (-(ν:ℂ)))
    (hW : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0) (X Y : ℝ) :
    niaGreenJump p ell hell ν X Y =
      2*Complex.I*(ν:ℂ)*(niaStrengthReal p ell ν:ℂ)*
        (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X*
        (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Y/
        (ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))*ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ))) := by
  have hL := (nia_density_fullW_nonzero_banks p ell hell hν).mp hW
  let x := min X Y
  let y := max X Y
  have hr := ContinuedUP.fullW_at p ell hell 1 (-(ν:ℂ)) y
  have hl := ContinuedUP.fullW_at p ell hell (-1) (-(ν:ℂ)) y
  have ht := nia_density_quotient_algebra
    ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value y)
    (deriv (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value y)
    (ContinuedUP.value p ell 1 (-(ν:ℂ)) y) (ContinuedUP.first p ell 1 (-(ν:ℂ)) y)
    (ContinuedUP.value p ell (-1) (-(ν:ℂ)) y) (ContinuedUP.first p ell (-1) (-(ν:ℂ)) y)
    (by rwa [←hr]) (by rwa [←hl])
  rw [←hr,←hl,nia_density_pair_W p ell hell hν y] at ht
  have hxy : (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value x*
      (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value y =
      (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X*
      (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Y := by
    dsimp [x,y]
    rcases le_total X Y with h|h <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,mul_comm]
  unfold niaGreenJump
  rw [ContinuedUP.green_quotient,ContinuedUP.green_quotient]
  change _ = _
  calc
    _ = (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value x*
      (ContinuedUP.value p ell 1 (-(ν:ℂ)) y/ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))-
        ContinuedUP.value p ell (-1) (-(ν:ℂ)) y/ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ))) := by ring
    _ = _ := by
      rw [ht]
      calc
        _ = (2*Complex.I*(ν:ℂ)*(niaStrengthReal p ell ν:ℂ))*
            ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value x*
              (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value y)/
              (ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))*ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ))) := by ring
        _ = _ := by rw [hxy]; ring

theorem nia_density_normW_discontinuity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (hreg : HorizonNonresonant (-(ν:ℂ)))
    (hW : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0) (X Y : ℝ) :
    niaGreenJump p ell hell ν X Y =
      2*Complex.I*(ν:ℂ)*(niaStrengthReal p ell ν:ℂ)*
        (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X*
        (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Y/
        ((‖ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))‖^2:ℝ):ℂ) := by
  rw [nia_density_actual_discontinuity p ell hell hν hreg hW X Y,
    nia_density_fullW_product p ell hell hν]

noncomputable def niaRealDensity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (ν X Y : ℝ) : ℝ :=
  ν*niaStrengthReal p ell ν*((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X).re*
    ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Y).re/
      (Real.pi*‖ContinuedUP.fullW p ell hell 1 (-(ν:ℂ))‖^2)

end RWZ
