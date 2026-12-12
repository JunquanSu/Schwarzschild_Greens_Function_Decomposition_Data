import RWZ.ActualBankDarbouxOffSource

namespace RWZ.ActualBankDarboux.Controls
open Complex ExteriorJost

/-- Explicit clean rational-complex fixture; shares no actual mode evaluator. -/
theorem known_C : (2:ℂ)^2-(1+I)^2 = 4-2*I := by ring_nf; simp; ring

theorem clean_factor : ((2:ℂ)+(1+I))*(2-(1+I))/
    ((2^2-(1+I)^2)*(-2*(1+I))) = 1/(-2*(1+I)) := by
  apply Complex.ext <;> norm_num [pow_two,Complex.div_re,Complex.div_im,Complex.normSq]

/-- Missing C gives the nonzero residual -1/4+5i/4 at the reserved fixture. -/
theorem missing_denominator :
    ((2:ℂ)+(1+I))*(2-(1+I))/(-2*(1+I))-1/(-2*(1+I)) = -1/4+5*I/4 := by
  apply Complex.ext <;> norm_num [pow_two,Complex.div_re,Complex.div_im,Complex.normSq]

/-- Incorrect source-end -partial_Y gives the nonzero residual -(1+i)/2. -/
theorem wrong_source_sign :
    ((2:ℂ)+(1+I))*(2+(1+I))/
      ((2^2-(1+I)^2)*(-2*(1+I)))-1/(-2*(1+I)) = -1/2-I/2 := by
  apply Complex.ext <;> norm_num [pow_two,Complex.div_re,Complex.div_im,Complex.normSq]

theorem wrong_factor_rejected :
    ((2:ℂ)+(1+I))*(2-(1+I))/
      ((2^2+(1+I)^2)*(-2*(1+I))) ≠ 1/(-2*(1+I)) := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [pow_two,Complex.div_re,Complex.div_im,Complex.normSq] at hr

theorem both_banks_nonvacuous :
    (-1-I) ∈ rayDampingDomain 1 ∧ (-1+I) ∈ rayDampingDomain (-1) := by
  norm_num [rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im]

/-- Strict physical k banks instantiate genuine lower half-plane points. -/
theorem both_lower_k :
    -I*(1-I) ∈ rayDampingDomain 1 ∧ -I*(-1-I) ∈ rayDampingDomain (-1) := by
  constructor <;> apply lower_bank_domain <;> norm_num

/-- Automatic factors proved at actual ell2 on BOTH lower banks. -/
theorem actual_lower_guards :
    ((darbouxGamma (multipoleL 2):ℂ)+(-I*(1-I)) ≠ 0 ∧
      (darbouxGamma (multipoleL 2):ℂ)-(-I*(1-I)) ≠ 0) ∧
    ((darbouxGamma (multipoleL 2):ℂ)+(-I*(-1-I)) ≠ 0 ∧
      (darbouxGamma (multipoleL 2):ℂ)-(-I*(-1-I)) ≠ 0) :=
  ⟨(guards both_lower_k.1 _).2,(guards both_lower_k.2 _).2⟩

end RWZ.ActualBankDarboux.Controls
