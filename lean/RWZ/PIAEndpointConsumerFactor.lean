import RWZ.PIAEndpointConsumer

namespace RWZ.RightJost
open RWZ.ExteriorJost GreenKernel Set Filter Complex MeasureTheory
open scoped Topology

noncomputable def piaEndpointUnitBound (p : Parity) (ell : ℕ) : ℝ :=
  Real.exp (potentialMass (physicalPotential p ell))
noncomputable def piaEndpointProductError (p : Parity) (ell : ℕ) : ℝ :=
  piaEndpointUnitBound p ell*potentialMass (physicalPotential p ell)*
    (piaEndpointUnitBound p ell+1)

theorem pia_endpoint_actual_product_error (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X Y : ℝ} (hν : 1≤ν) (hX : 0<X) (hY : 0<Y) :
    ‖piaNormalizedUp p ell ν X*piaNormalizedUp p ell ν Y-1‖≤
      piaEndpointProductError p ell/ν := by
  have hx := pia_endpoint_up_unit_error p ell hell hν hX
  have hy := pia_endpoint_up_unit_error p ell hell hν hY
  have hYb := pia_endpoint_up_normalized_bound p ell hell hν hY
  have hQ : 0≤potentialMass (physicalPotential p ell) := integral_nonneg (fun t=>abs_nonneg _)
  have hνp : 0<ν := lt_of_lt_of_le zero_lt_one hν
  rw [show piaNormalizedUp p ell ν X*piaNormalizedUp p ell ν Y-1=
    (piaNormalizedUp p ell ν X-1)*piaNormalizedUp p ell ν Y+
      (piaNormalizedUp p ell ν Y-1) by ring]
  calc
    _≤‖(piaNormalizedUp p ell ν X-1)*piaNormalizedUp p ell ν Y‖+
        ‖piaNormalizedUp p ell ν Y-1‖ := norm_add_le _ _
    _≤(piaEndpointUnitBound p ell*potentialMass (physicalPotential p ell)/ν)*
        piaEndpointUnitBound p ell+piaEndpointUnitBound p ell*potentialMass (physicalPotential p ell)/ν := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hx hYb (norm_nonneg _) (by unfold piaEndpointUnitBound; positivity)) hy
    _=_ := by unfold piaEndpointProductError; ring

theorem pia_endpoint_actual_product_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X Y : ℝ} (hν : 1≤ν) (hX : 0<X) (hY : 0<Y) :
    ‖piaNormalizedUp p ell ν X*piaNormalizedUp p ell ν Y‖≤piaEndpointUnitBound p ell^2 := by
  rw [norm_mul,pow_two]
  exact mul_le_mul (pia_endpoint_up_normalized_bound p ell hell hν hX)
    (pia_endpoint_up_normalized_bound p ell hell hν hY) (norm_nonneg _)
    (by unfold piaEndpointUnitBound; positivity)

/-- Exact ACTUAL density at the ultraviolet front. Zero frequency is not
included and no individual origin subtraction/indentation is asserted. -/
theorem pia_endpoint_actual_density (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X Y : ℝ} (hν : 0<ν) (hX : 0<X) (hY : 0<Y) :
    piaCutDensity p ell ν X Y (X+Y)=
      Complex.I*(niaStrengthReal p ell ν:ℂ)/(2*(ν:ℂ))*
        (piaNormalizedUp p ell ν X*piaNormalizedUp p ell ν Y) := by
  have hq : piaStrength p ell ν=-Complex.I*(niaStrengthReal p ell ν:ℂ) := by
    rw [←cut_strength_i_pia_real p ell hell hν]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [pia_density_factor p ell hell hν hX hY,hq]
  unfold piaNormalizedUp
  simp only [Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

def piaEndpointParityPhase : Parity → ℝ
  | .axial => 1
  | .polar => -1

theorem pia_endpoint_parity_phase_abs (p : Parity) : |piaEndpointParityPhase p|=1 := by
  cases p <;> norm_num [piaEndpointParityPhase]

end RWZ.RightJost
