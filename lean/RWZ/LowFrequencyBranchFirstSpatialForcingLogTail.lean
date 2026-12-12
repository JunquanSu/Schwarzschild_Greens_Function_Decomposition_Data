import RWZ.LowFrequencyBranchFirstSpatialForcingGeometry

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter MeasureTheory
open scoped Topology

private theorem quadratic_log_ratio_limit (C D : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x^2+C*Real.log x+D)/x) atTop (𝓝 0) := by
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [one_mul,add_zero,pow_one] at h2 h1
  have h0 := tendsto_inv_atTop_zero.const_mul D
  have hs := (h2.add (h1.const_mul C)).add h0
  simp only [add_zero,mul_zero,zero_add] at hs
  convert hs using 1
  funext x
  ring

theorem log_square_over_radius_limit (C : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x+C)^2/x) atTop (𝓝 0) := by
  convert quadratic_log_ratio_limit (2*C) (C^2) using 1
  funext x
  ring

/-- Genuine ordinary L1 tail, with the exact primitive and limit.
This is consumed by the actual spatial first-forcing primitive. -/
theorem log_square_tail (C : ℝ) {T : ℝ} (hT : 0<T) :
    IntegrableOn (fun x : ℝ => (Real.log x+C)^2/x^2) (Ioi T) ∧
      (∫ x : ℝ in Ioi T,(Real.log x+C)^2/x^2)=
        ((Real.log T+C)^2+2*(Real.log T+C)+2)/T := by
  have hd (x : ℝ) (hx : x∈Ici T) :
      HasDerivAt (fun x : ℝ => -((Real.log x+C)^2+2*(Real.log x+C)+2)/x)
        ((Real.log x+C)^2/x^2) x := by
    have hxp : 0<x := hT.trans_le hx
    have hl := (Real.hasDerivAt_log hxp.ne').add_const C
    apply ((((hl.pow 2).add (hl.const_mul 2)).add_const 2).neg.div (hasDerivAt_id x) hxp.ne').congr_deriv
    simp only [id_eq]
    field_simp [hxp.ne']
  have hp (x : ℝ) (_hx : x∈Ioi T) : 0≤(Real.log x+C)^2/x^2 := by positivity
  have hlim : Tendsto (fun x : ℝ => -((Real.log x+C)^2+2*(Real.log x+C)+2)/x) atTop (𝓝 0) := by
    have hh := (quadratic_log_ratio_limit (2*C+2) (C^2+2*C+2)).neg
    simp only [neg_zero] at hh
    convert hh using 1
    funext x;ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hlim,?_⟩
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hlim
  simpa only [zero_sub,neg_div,neg_neg] using hh

end RWZ.LowFrequencyBranchFirst.SpatialForcing
