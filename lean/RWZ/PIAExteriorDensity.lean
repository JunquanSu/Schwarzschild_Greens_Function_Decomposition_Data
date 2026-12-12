import RWZ.PIAExteriorModel

namespace RWZ.RightJost
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem pia_exterior_density_time_factor (p : Parity) (ell : ℕ) (ν X Y d : ℝ) :
    piaCutDensity p ell ν X Y (X+Y+d)=
      Complex.exp ((ν:ℂ)*(d:ℂ))*piaCutDensity p ell ν X Y (X+Y) := by
  unfold piaCutDensity
  rw [show (ν:ℂ)*((X+Y+d:ℝ):ℂ)=(ν:ℂ)*(d:ℂ)+(ν:ℂ)*((X+Y:ℝ):ℂ) by push_cast;ring,
    Complex.exp_add]
  ring

theorem pia_exterior_shifted_leading (p : Parity) (N : ℕ) (x : ℝ) :
    piaEndpointLeading p ((N:ℝ)+x)=
      (2*Complex.I*(piaEndpointParityPhase p:ℂ))*
        (Real.cos (2*Real.pi*x):ℂ)/(((N:ℝ)+x:ℝ):ℂ) := by
  unfold piaEndpointLeading
  rw [show 2*Real.pi*((N:ℝ)+x)=2*Real.pi*x+(N:ℝ)*(2*Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

noncomputable def piaExteriorRemainderConstant (p : Parity) (ell : ℕ) (Cq : ℝ) : ℝ :=
  (Cq*piaEndpointUnitBound p ell^2+4*piaEndpointProductError p ell)/2

theorem pia_exterior_remainder_constant_nonneg (p : Parity) (ell : ℕ)
    {Cq : ℝ} (hCq : 0≤Cq) : 0≤piaExteriorRemainderConstant p ell Cq := by
  have hM : 0≤potentialMass (physicalPotential p ell) :=
    integral_nonneg (fun t => abs_nonneg _)
  unfold piaExteriorRemainderConstant piaEndpointProductError piaEndpointUnitBound
  positivity

/-- Actual density, conditional only on the explicitly displayed strength
error at this frequency. The finite pointwise bound will be integrated over
unit windows; density nonvanishing alone is not an integral-divergence test. -/
theorem pia_exterior_scaled_window_error_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y d Cq x : ℝ} {N : ℕ} (hX : 0<X) (hY : 0<Y) (hd : 0<d) (hCq : 0≤Cq)
    (hN : 1≤(N:ℝ)) (hx : x∈Icc (0:ℝ) 1)
    (hq : |niaStrengthReal p ell ((N:ℝ)+x)-
      4*piaEndpointParityPhase p*Real.cos (2*Real.pi*((N:ℝ)+x))|≤Cq/Real.sqrt ((N:ℝ)+x)) :
    ‖(((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)*
        piaCutDensity p ell ((N:ℝ)+x) X Y (X+Y+d)-
      (2*Complex.I*(piaEndpointParityPhase p:ℂ))*
        ((Real.exp (d*x)*Real.cos (2*Real.pi*x)*((N:ℝ)/((N:ℝ)+x)):ℝ):ℂ)‖≤
      piaExteriorRemainderConstant p ell Cq*Real.exp d/Real.sqrt (N:ℝ) := by
  have hNp : 0<(N:ℝ) := zero_lt_one.trans_le hN
  have hν : 1≤(N:ℝ)+x := hN.trans (by linarith only [hx.1])
  have hνp : 0<(N:ℝ)+x := zero_lt_one.trans_le hν
  have hsn : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hNp
  have hsν : 0<Real.sqrt ((N:ℝ)+x) := Real.sqrt_pos.mpr hνp
  have herr := pia_endpoint_remainder_given_strength p ell hell hν hX hY hCq hq
  have he :
      (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)*piaCutDensity p ell ((N:ℝ)+x) X Y (X+Y+d)-
        (2*Complex.I*(piaEndpointParityPhase p:ℂ))*
          ((Real.exp (d*x)*Real.cos (2*Real.pi*x)*((N:ℝ)/((N:ℝ)+x)):ℝ):ℂ)=
      (((N:ℝ)*Real.exp (d*x):ℝ):ℂ)*piaEndpointRemainder p ell ((N:ℝ)+x) X Y := by
    rw [pia_exterior_density_time_factor]
    have hp : (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)*
        Complex.exp ((((N:ℝ)+x:ℝ):ℂ)*(d:ℂ))=
        (((N:ℝ)*Real.exp (d*x):ℝ):ℂ) := by
      push_cast
      rw [mul_assoc,←Complex.exp_add]
      congr 1
      congr 1
      ring
    rw [←mul_assoc,hp]
    unfold piaEndpointRemainder
    rw [pia_exterior_shifted_leading]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hNp (Real.exp_pos _))]
  have hexd : Real.exp (d*x)≤Real.exp d := Real.exp_le_exp.mpr (by nlinarith only [hx.2,hd])
  have hC := pia_exterior_remainder_constant_nonneg p ell hCq
  calc
    _≤((N:ℝ)*Real.exp (d*x))*(piaExteriorRemainderConstant p ell Cq/
        (((N:ℝ)+x)*Real.sqrt ((N:ℝ)+x))) := mul_le_mul_of_nonneg_left herr (by positivity)
    _≤((N:ℝ)*Real.exp d)*(piaExteriorRemainderConstant p ell Cq/
        ((N:ℝ)*Real.sqrt (N:ℝ))) := by
      gcongr <;> linarith only [hx.1]
    _=_ := by field_simp;ring

end RWZ.RightJost
