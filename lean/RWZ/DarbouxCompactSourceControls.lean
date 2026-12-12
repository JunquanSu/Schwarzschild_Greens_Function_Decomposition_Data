import RWZ.DarbouxCompactSourcePhysical
import RWZ.DarbouxCompactSourceBank

namespace RWZ.DarbouxCompactSource
open Set Filter GreenKernel PhysicalCompactInverse ExteriorJost
open scoped Topology

/-- A nonzero source separates +Id from -Id whenever the ordinary C is nonzero. -/
theorem plus_minus_separated (a b C : ℂ) (hb : b≠0) (hC : C≠0) :
    (a+b)/C≠(a-b)/C := by
  intro he
  have hh := (div_left_inj' hC).mp he
  have hz : b=0 := by linear_combination (1/2:ℂ)*hh
  exact hb hz

/-- Wrong -Id cannot be an actual physical operator at a nonzero source point. -/
theorem physical_wrong_Id_rejected (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    (hC : (darbouxGamma (multipoleL ell):ℂ)^2-s^2≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (X : ℝ) (hfx : f X≠0) :
    physicalAction .polar ell hell s hs f X≠
      (darbouxWave (physicalDarbouxU (multipoleL ell))
        (physicalAction .axial ell hell s hs
          (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) X-f X)/
        ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) := by
  rw [congrFun (physical_operator_identity ell hell s hs hC hf hfc) X]
  exact plus_minus_separated _ _ _ hfx hC

namespace Controls

theorem actual_C_at_one : frequencyFactor (multipoleL 2) 1=15 := by
  norm_num [frequencyFactor,multipoleL,darbouxGamma]

/-- Exact pre-registered free fixture; wrong -Id has this nonzero operator residual. -/
theorem wrong_Id_scalar_residual : -(2:ℂ)/(7+4*Complex.I)=(-14+8*Complex.I)/65 := by
  apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem wrong_Id_scalar_nonzero : ((-14:ℂ)+8*Complex.I)/65≠0 := by
  intro he
  have hh := congrArg Complex.re he
  norm_num [Complex.div_re,Complex.normSq_apply] at hh

theorem both_strict_banks : (1-2*Complex.I:ℂ)∈rayDampingDomain 1 ∧
    (1+2*Complex.I:ℂ)∈rayDampingDomain (-1) := by
  norm_num [rayDampingDomain,damping,speed,Complex.mul_re]

/-- Actual lower banks remain explicit nonpole domains, rather than decaying-axis uniqueness. -/
theorem actual_lower_factor_guards :
    frequencyFactor (multipoleL 2) (-1-2*Complex.I)≠0 ∧
      frequencyFactor (multipoleL 2) (-1+2*Complex.I)≠0 := by
  constructor
  · exact ActualBankDarboux.frequency_factor_nonzero 2
      (show (-1-2*Complex.I:ℂ)∈rayDampingDomain 1 by
        norm_num [rayDampingDomain,damping,speed,Complex.mul_re])
  · exact ActualBankDarboux.frequency_factor_nonzero 2
      (show (-1+2*Complex.I:ℂ)∈rayDampingDomain (-1) by
        norm_num [rayDampingDomain,damping,speed,Complex.mul_re])

end Controls
end RWZ.DarbouxCompactSource
