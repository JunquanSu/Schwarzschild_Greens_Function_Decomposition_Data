import RWZ.NIAHighFrequencyParityRows

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

/-- Quantitative finite-frequency Darboux value conversion. Its 2gamma
cutoff explicitly clears the AS denominator; no limiting division is used. -/
theorem darboux_value_error {ν γ Ch Cp : ℝ} {U h p z h0 z0 : ℂ}
    (hν : 1≤ν) (hγ : 0≤γ) (hcut : 2*γ≤ν) (hCh : 0≤Ch) (hCp : 0≤Cp)
    (he : ((γ:ℂ)-(ν:ℂ))*z=(-(ν:ℂ))*p+U*h)
    (hh : ‖h-h0‖≤Ch/Real.sqrt ν) (hp : ‖p-z0‖≤Cp/Real.sqrt ν)
    (hh0 : ‖h0‖≤1) (hz0 : ‖z0‖≤1) :
    ‖z-z0‖≤(2*Cp+2*‖U‖*Ch+2*(‖U‖+γ))/Real.sqrt ν := by
  have hnp : 0<ν := zero_lt_one.trans_le hν
  have hsp : 0<Real.sqrt ν := Real.sqrt_pos.mpr hnp
  have hd : 0<ν-γ := by linarith
  have hden : (γ:ℂ)-(ν:ℂ)≠0 := by
    rw [←Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hid : z-z0= ((-(ν:ℂ))*(p-z0)+U*(h-h0)+(U*h0-(γ:ℂ)*z0))/((γ:ℂ)-(ν:ℂ)) := by
    apply (eq_div_iff hden).2
    linear_combination he
  have hb : ‖U*h0-(γ:ℂ)*z0‖≤‖U‖+γ := by
    calc
      _≤‖U*h0‖+‖(γ:ℂ)*z0‖ := norm_sub_le _ _
      _≤‖U‖*1+γ*1 := by
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hγ]
        exact add_le_add (mul_le_mul_of_nonneg_left hh0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hz0 hγ)
      _=_ := by ring
  have hnum : ‖(-(ν:ℂ))*(p-z0)+U*(h-h0)+(U*h0-(γ:ℂ)*z0)‖≤
      ν*(Cp/Real.sqrt ν)+‖U‖*(Ch/Real.sqrt ν)+(‖U‖+γ) := by
    calc
      _≤‖(-(ν:ℂ))*(p-z0)+U*(h-h0)‖+‖U*h0-(γ:ℂ)*z0‖ := norm_add_le _ _
      _≤(‖(-(ν:ℂ))*(p-z0)‖+‖U*(h-h0)‖)+(‖U‖+γ) := add_le_add (norm_add_le _ _) hb
      _≤_ := by
        rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hnp]
        exact add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left hp hnp.le)
          (mul_le_mul_of_nonneg_left hh (norm_nonneg _))) _
  have hnD : ‖(γ:ℂ)-(ν:ℂ)‖=ν-γ := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : γ-ν<0)]
    ring
  have hB : 0≤ν*(Cp/Real.sqrt ν)+‖U‖*(Ch/Real.sqrt ν)+(‖U‖+γ) := by positivity
  have hinv : 1/ν≤1/Real.sqrt ν := by
    apply one_div_le_one_div_of_le hsp
    nlinarith [Real.sq_sqrt hnp.le]
  have hi1 : 1/ν≤1 := (div_le_one hnp).mpr hν
  rw [hid,norm_div,hnD]
  calc
    _≤(ν*(Cp/Real.sqrt ν)+‖U‖*(Ch/Real.sqrt ν)+(‖U‖+γ))/(ν-γ) :=
      div_le_div_of_nonneg_right hnum hd.le
    _≤(ν*(Cp/Real.sqrt ν)+‖U‖*(Ch/Real.sqrt ν)+(‖U‖+γ))/(ν/2) :=
      div_le_div_of_nonneg_left hB (half_pos hnp) (by linarith)
    _=2*Cp/Real.sqrt ν+(2*‖U‖*Ch/Real.sqrt ν)*(1/ν)+2*(‖U‖+γ)*(1/ν) := by
      field_simp [hnp.ne',hsp.ne']
      ring
    _≤2*Cp/Real.sqrt ν+2*‖U‖*Ch/Real.sqrt ν+2*(‖U‖+γ)*(1/Real.sqrt ν) :=
      add_le_add (add_le_add_left (mul_le_of_le_one_right (by positivity) hi1) _)
        (mul_le_mul_of_nonneg_left hinv (by positivity))
    _=_ := by ring

end RWZ.NIAHighFrequency
