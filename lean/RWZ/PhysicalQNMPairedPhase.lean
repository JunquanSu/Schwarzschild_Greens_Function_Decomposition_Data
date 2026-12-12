import RWZ.PhysicalQNMPairedConjugate

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

noncomputable def phaseScale : ℝ := 1/(4*Real.pi*Real.exp (2*Real.pi*height))

theorem phaseScale_pos : 0 < phaseScale := by unfold phaseScale; positivity

theorem center_multiplier (n : ℕ) : PhysicalIncidenceN1.mu (PhysicalQNM.center n) =
    (-1:ℂ)^n*(-Complex.I)*(Real.exp (2*Real.pi*height):ℂ) := by
  have hp : 2*(Real.pi:ℂ)*Complex.I*PhysicalQNM.center n =
      ((2*Real.pi*height:ℝ):ℂ)+(-(Real.pi:ℂ)/2*Complex.I)+(n:ℂ)*(-(Real.pi:ℂ)*Complex.I) := by
    simp only [PhysicalQNM.center,realCenter]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [PhysicalIncidenceN1.mu,horizonFloquetMultiplier,hp,Complex.exp_add,Complex.exp_add,
    Complex.exp_nat_mul,Complex.exp_neg_pi_div_two_mul_I]
  have he : Complex.exp (-(Real.pi:ℂ)*Complex.I) = -1 := by
    rw [neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  rw [he,←Complex.ofReal_exp]
  ring

theorem center_leading_amplitude (n : ℕ) :
    -(realCenter n:ℂ)*centerLeading n = (-1:ℂ)^n*Complex.I*(phaseScale:ℂ) := by
  have hR0 : (realCenter n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne'
  have hid : -(realCenter n:ℂ)*centerLeading n = 1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)) := by
    simp only [centerLeading,div_eq_mul_inv,mul_inv_rev,one_mul]
    linear_combination ((1/4:ℂ)*(Real.pi:ℂ)⁻¹*(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹)*(mul_inv_cancel₀ hR0)
  rw [hid,center_multiplier]
  simp [phaseScale,div_eq_mul_inv,mul_inv_rev,inv_pow,Complex.inv_I]
  have hneg : ((-1:ℂ)⁻¹) = -1 := by norm_num
  have hinv : ((-1:ℂ)^n)⁻¹ = (-1:ℂ)^n := by rw [←inv_pow,hneg]
  rw [hinv]
  ring

theorem center_leading_amplitude_norm (n : ℕ) : ‖-(realCenter n:ℂ)*centerLeading n‖ = phaseScale := by
  rw [center_leading_amplitude,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    Complex.norm_I,one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos phaseScale_pos]

noncomputable def leadingMode (n : ℕ) (δ : ℝ) : ℂ :=
  Complex.exp (-Complex.I*(height:ℂ)*(δ:ℂ))*(-(realCenter n:ℂ)*centerLeading n)

noncomputable def leadingPair (n : ℕ) (δ : ℝ) : ℂ := leadingMode n δ+conj (leadingMode n δ)

theorem leadingPair_formula (n : ℕ) (δ : ℝ) :
    leadingPair n δ = ((2*phaseScale*(-1:ℝ)^n*Real.sin (height*δ):ℝ):ℂ) := by
  have he : -Complex.I*(height:ℂ)*(δ:ℂ) = ((-(height*δ):ℝ):ℂ)*Complex.I := by push_cast; ring
  have hex : Complex.exp (-Complex.I*(height:ℂ)*(δ:ℂ)) =
      (Real.cos (height*δ):ℂ)-Complex.I*(Real.sin (height*δ):ℂ) := by
    rw [he,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  have hm : leadingMode n δ = ((Real.cos (height*δ):ℂ)-Complex.I*(Real.sin (height*δ):ℂ))*
      (((-1:ℝ)^n:ℝ):ℂ)*Complex.I*(phaseScale:ℂ) := by
    rw [leadingMode,center_leading_amplitude,hex]
    push_cast
    ring
  rw [leadingPair,hm]
  simp only [map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination (-2*(phaseScale:ℂ)*(((-1:ℝ)^n:ℝ):ℂ)*(Real.sin (height*δ):ℂ))*Complex.I_mul_I

theorem leadingPair_norm (n : ℕ) (δ : ℝ) :
    ‖leadingPair n δ‖ = 2*phaseScale*|Real.sin (height*δ)| := by
  have hpos := phaseScale_pos
  rw [leadingPair_formula,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,
    abs_of_pos (show 0 < 2*phaseScale by positivity),abs_neg,abs_one,one_pow,mul_one]

/-- Exact exceptional set. It is NOT removed from strict-outside
acceptance; the missing physical first correction is recorded separately. -/
theorem leadingPair_zero_iff (n : ℕ) (δ : ℝ) :
    leadingPair n δ = 0 ↔ Real.sin (height*δ) = 0 := by
  have hpos := phaseScale_pos
  rw [←norm_eq_zero,leadingPair_norm,mul_eq_zero]
  have hp : 2*phaseScale ≠ 0 := ne_of_gt (by positivity)
  simp only [hp,false_or,abs_eq_zero]

theorem opposite_k_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) :
    Complex.I*conj (sPole ell hell n) = -conj (kPole ell hell n) := by
  simp [kPole]

end RWZ.PhysicalQNMPaired
