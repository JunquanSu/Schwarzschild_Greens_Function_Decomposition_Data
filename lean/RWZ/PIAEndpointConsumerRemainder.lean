import RWZ.PIAEndpointConsumerFactor

namespace RWZ.RightJost
open RWZ.ExteriorJost GreenKernel Set Filter Complex MeasureTheory
open scoped Topology

noncomputable def piaEndpointLeading (p : Parity) (ν : ℝ) : ℂ :=
  2*Complex.I*(piaEndpointParityPhase p:ℂ)*(Real.cos (2*Real.pi*ν):ℂ)/(ν:ℂ)

noncomputable def piaEndpointRemainder (p : Parity) (ell : ℕ) (ν X Y : ℝ) : ℂ :=
  piaCutDensity p ell ν X Y (X+Y)-piaEndpointLeading p ν

theorem pia_endpoint_leading_abs (p : Parity) (ν : ℝ) :
    |4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤4 := by
  rw [abs_mul,abs_mul,pia_endpoint_parity_phase_abs]
  norm_num only [show |(4:ℝ)|=4 by norm_num,mul_one]
  nlinarith only [Real.abs_cos_le_one (2*Real.pi*ν)]

/-- CONDITIONAL instrument. The displayed premise is the still separate
actual high-frequency strength estimate; it is NOT established here. All
UP/product/density objects on the conclusion side are the actual families. -/
theorem pia_endpoint_remainder_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X Y Cq : ℝ} (hν : 1≤ν) (hX : 0<X) (hY : 0<Y) (hCq : 0≤Cq)
    (hq : |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν) :
    ‖piaEndpointRemainder p ell ν X Y‖≤
      ((Cq*piaEndpointUnitBound p ell^2+4*piaEndpointProductError p ell)/2)/
        (ν*Real.sqrt ν) := by
  have hνp : 0<ν := lt_of_lt_of_le zero_lt_one hν
  have hsp : 0<Real.sqrt ν := Real.sqrt_pos.mpr hνp
  have hs : Real.sqrt ν≤ν := by
    have hsq := Real.sq_sqrt hνp.le
    nlinarith only [hsq,Real.sqrt_nonneg ν,hν]
  let F := piaNormalizedUp p ell ν X*piaNormalizedUp p ell ν Y
  let q0 : ℝ := 4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)
  have hF : ‖F‖≤piaEndpointUnitBound p ell^2 := pia_endpoint_actual_product_bound p ell hell hν hX hY
  have hFerr : ‖F-1‖≤piaEndpointProductError p ell/ν := pia_endpoint_actual_product_error p ell hell hν hX hY
  have hQ : 0≤potentialMass (physicalPotential p ell) := integral_nonneg (fun t=>abs_nonneg _)
  have hCp : 0≤piaEndpointProductError p ell := by
    unfold piaEndpointProductError piaEndpointUnitBound
    positivity
  have hq0 : ‖(q0:ℂ)‖≤4 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,q0] using pia_endpoint_leading_abs p ν
  have hqc : ‖(niaStrengthReal p ell ν:ℂ)-(q0:ℂ)‖≤Cq/Real.sqrt ν := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,q0] using hq
  have he : piaEndpointRemainder p ell ν X Y=
      (Complex.I/(2*(ν:ℂ)))*
        (((niaStrengthReal p ell ν:ℂ)-(q0:ℂ))*F+(q0:ℂ)*(F-1)) := by
    rw [piaEndpointRemainder,pia_endpoint_actual_density p ell hell hνp hX hY]
    dsimp [piaEndpointLeading,F,q0]
    push_cast
    ring
  have hscale : ‖Complex.I/(2*(ν:ℂ))‖=1/(2*ν) := by
    rw [norm_div,norm_mul,Complex.norm_I]
    norm_num only [norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hνp]
  rw [he,norm_mul,hscale]
  have hsum : ‖((niaStrengthReal p ell ν:ℂ)-(q0:ℂ))*F+(q0:ℂ)*(F-1)‖≤
      (Cq/Real.sqrt ν)*piaEndpointUnitBound p ell^2+4*(piaEndpointProductError p ell/ν) := by
    have hp1 : ‖((niaStrengthReal p ell ν:ℂ)-(q0:ℂ))*F‖≤
        (Cq/Real.sqrt ν)*piaEndpointUnitBound p ell^2 := by
      rw [norm_mul]
      exact mul_le_mul hqc hF (norm_nonneg _) (by positivity)
    have hp2 : ‖(q0:ℂ)*(F-1)‖≤4*(piaEndpointProductError p ell/ν) := by
      rw [norm_mul]
      exact mul_le_mul hq0 hFerr (norm_nonneg _) (by norm_num)
    apply (norm_add_le _ _).trans
    exact add_le_add hp1 hp2
  have hdiv : piaEndpointProductError p ell/ν≤piaEndpointProductError p ell/Real.sqrt ν :=
    div_le_div_of_nonneg_left hCp hsp hs
  calc
    _≤(1/(2*ν))*((Cq/Real.sqrt ν)*piaEndpointUnitBound p ell^2+
        4*(piaEndpointProductError p ell/ν)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _≤(1/(2*ν))*((Cq/Real.sqrt ν)*piaEndpointUnitBound p ell^2+
        4*(piaEndpointProductError p ell/Real.sqrt ν)) := by
      gcongr
    _=_ := by ring

end RWZ.RightJost
