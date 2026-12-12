import RWZ.LowFrequencyBranchFirstClosedSegment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory
open scoped Topology

noncomputable def closedInfinity (ell : ℕ) : ℂ :=
  limUnder atTop (fun r : ℝ => closedPrimitive ell (r:ℂ))

theorem actual_closed_forcing_real_integrable (ell : ℕ) :
    IntegrableOn (fun r : ℝ => SphericalVolterraPrimitive.forcing ell (r:ℂ)) (Ioi 1) := by
  obtain ⟨C,hC,hbound⟩ := actual_closed_forcing_exterior_bound ell
  have hi : IntegrableOn (fun r : ℝ => C/r^3) (Ioi 1) := by
    have hh := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) (by norm_num : (0:ℝ)<1)).const_mul C
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : (1:ℝ)<r := hr
    rw [Real.rpow_neg (by linarith : 0≤r) 3,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rfl
  have hc : ContinuousOn (fun r : ℝ => SphericalVolterraPrimitive.forcing ell (r:ℂ)) (Ioi 1) := by
    intro r hr
    have hr1 : (1:ℝ)<r := hr
    exact ((actual_closed_forcing_differentiable ell).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change 0<r;linarith :
        (r:ℂ)∈{z:ℂ | 0<z.re}))).continuousAt.comp Complex.continuous_ofReal.continuousAt |>.continuousWithinAt
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr1 : (1:ℝ)<r := hr
  have hh := hbound (r:ℂ) (by change 0≤r;linarith : 0≤(r:ℂ).re) (by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<r)] using hr1.le)
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<r)] using hh

/-- The real primitive limit exists by genuine derivative-tail
integrability. `closedInfinity` is not an assigned endpoint value. -/
theorem actual_closed_primitive_real_limit (ell : ℕ) :
    Tendsto (fun r : ℝ => closedPrimitive ell (r:ℂ)) atTop (𝓝 (closedInfinity ell)) := by
  apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a:=1) (f':=fun r : ℝ => SphericalVolterraPrimitive.forcing ell (r:ℂ))
  · intro r hr
    have hr1 : (1:ℝ)<r := hr
    exact (actual_closed_primitive_derivative ell (by change 0<r;linarith : 0<(r:ℂ).re)).comp_ofReal
  · exact actual_closed_forcing_real_integrable ell

end RWZ.LowFrequencyBranchFirst.FreePath
