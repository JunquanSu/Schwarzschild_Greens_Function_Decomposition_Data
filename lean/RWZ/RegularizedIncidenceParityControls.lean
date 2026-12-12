import RWZ.RegularizedIncidenceParity

namespace RWZ.RegularizedIncidenceParity.Controls
open Complex ExteriorJost

theorem normalized_two_columns :
    RWZ.wronskian (2/5:ℂ) (-11/5) (1/3) (2/3)=1 := by norm_num [RWZ.wronskian]

theorem wrong_same_plus_columns :
    RWZ.wronskian (2/5:ℂ) (-11/5) (1/5) (2/5)=3/5 := by norm_num [RWZ.wronskian]

theorem wrong_same_minus_columns :
    RWZ.wronskian (2/3:ℂ) (-11/3) (1/3) (2/3)=5/3 := by norm_num [RWZ.wronskian]

theorem AS_plus_zero : (4:ℂ)+(-4)=0 := by norm_num
theorem AS_minus_nonzero : (4:ℂ)-(-4)=8 := by norm_num
theorem zero_frequency_guard : ¬ ((0:ℂ) ≠ 0) := by simp

theorem exact_ell2_radius : radius 2=54 := by
  rw [radius_formula 2 (by decide)]
  norm_num [multipoleL,darbouxGamma]

theorem cutoff_excludes_AS : ¬ radius 2 ≤ ‖-I*(4:ℂ)‖ := by
  rw [exact_ell2_radius]
  norm_num [norm_mul]

theorem NIA_approach : approach (-4*I) 0=1-5*I := by
  norm_num [approach]
  ring

theorem real_axis_approach : approach 4 0=5-I := by norm_num [approach]; ring
theorem wrong_outward_sign : ¬ (4+(1+I:ℂ)).im ≤ 0 := by norm_num
theorem equal_W_can_be_zero : RWZ.wronskian (1:ℂ) 1 1 1=0 := by norm_num [RWZ.wronskian]

theorem actual_strict_sample :
    PhysicalIncidence.Ainc .polar 2 (by decide) 1 (-3-4*I)=
      PhysicalIncidence.Ainc .axial 2 (by decide) 1 (-3-4*I) :=
  actual_Ainc_strict_parity 2 (by decide) (Or.inl rfl) (by
    norm_num [rayDampingDomain,damping,speed])

end RWZ.RegularizedIncidenceParity.Controls
