import RWZ.PIAEndpointConsumerIntegral

namespace RWZ
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def piaExteriorMoment (d : ℝ) : ℝ :=
  d*(Real.exp d-1)/(d^2+(2*Real.pi)^2)

theorem pia_exterior_moment_positive {d : ℝ} (hd : 0<d) : 0<piaExteriorMoment d := by
  unfold piaExteriorMoment
  apply div_pos
  · exact mul_pos hd (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd))
  · positivity

theorem exponential_cosine_unit_integral {d : ℝ} (hd : 0<d) :
    (∫ x : ℝ in (0:ℝ)..1, Real.exp (d*x)*Real.cos (2*Real.pi*x))=piaExteriorMoment d := by
  let b := 2*Real.pi
  let F := fun x : ℝ => Real.exp (d*x)*(d*Real.cos (b*x)+b*Real.sin (b*x))/(d^2+b^2)
  have hden : d^2+b^2≠0 := by dsimp [b]; positivity
  have hder (x : ℝ) : HasDerivAt F (Real.exp (d*x)*Real.cos (b*x)) x := by
    have he := ((hasDerivAt_id x).const_mul d).exp
    have hc := (((hasDerivAt_id x).const_mul b).cos).const_mul d
    have hs := (((hasDerivAt_id x).const_mul b).sin).const_mul b
    convert (he.mul (hc.add hs)).div_const (d^2+b^2) using 1
    dsimp only [F]
    field_simp [hden]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (d*x)*Real.cos (b*x)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (d*x)*Real.cos (b*x))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) hint
  simp only [F,b,mul_one,Real.cos_two_pi,Real.sin_two_pi,mul_zero,
    Real.exp_zero,Real.cos_zero,Real.sin_zero,zero_add,add_zero,one_mul] at hftc
  calc
    _=_ := hftc
    _=_ := by unfold piaExteriorMoment;ring

theorem pia_exterior_ratio_error {n x : ℝ} (hn : 0<n) (hx : x∈Icc (0:ℝ) 1) :
    |n/(n+x)-1|≤1/n := by
  have hnx : 0<n+x := add_pos_of_pos_of_nonneg hn hx.1
  have he : n/(n+x)-1= -x/(n+x) := by field_simp
  rw [he,abs_div,abs_neg,abs_of_nonneg hx.1,abs_of_pos hnx]
  calc
    x/(n+x)≤1/(n+x) := div_le_div_of_nonneg_right hx.2 hnx.le
    _≤1/n := one_div_le_one_div_of_le hn (by linarith only [hx.1])

/-- Fixed-unit-window moment for the growing oscillatory model, with an
explicit O(1/n) finite error. It is not a physical cut-strength theorem. -/
theorem pia_exterior_model_window_error {d n : ℝ} (hd : 0<d) (hn : 0<n) :
    |(∫ x : ℝ in (0:ℝ)..1, Real.exp (d*x)*Real.cos (2*Real.pi*x)*(n/(n+x)))-
      piaExteriorMoment d|≤Real.exp d/n := by
  have hnx (x : ℝ) (hx : x∈uIcc (0:ℝ) 1) : n+x≠0 := by
    rw [uIcc_of_le (by norm_num)] at hx
    exact (add_pos_of_pos_of_nonneg hn hx.1).ne'
  have hi : IntervalIntegrable (fun x : ℝ => Real.exp (d*x)*Real.cos (2*Real.pi*x)*(n/(n+x)))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul (by fun_prop)
    exact continuousOn_const.div (by fun_prop) hnx
  have hj : IntervalIntegrable (fun x : ℝ => Real.exp (d*x)*Real.cos (2*Real.pi*x)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (d*x)*Real.cos (2*Real.pi*x))).intervalIntegrable 0 1
  rw [←exponential_cosine_unit_integral hd,←intervalIntegral.integral_sub hi hj,←Real.norm_eq_abs]
  have hb (x : ℝ) (hx : x∈uIoc (0:ℝ) 1) :
      ‖Real.exp (d*x)*Real.cos (2*Real.pi*x)*(n/(n+x))-
        Real.exp (d*x)*Real.cos (2*Real.pi*x)‖≤Real.exp d/n := by
    have hxx : x∈Icc (0:ℝ) 1 := by
      rw [uIoc_of_le (by norm_num)] at hx
      exact ⟨hx.1.le,hx.2⟩
    have hr := pia_exterior_ratio_error hn hxx
    have he : Real.exp (d*x)≤Real.exp d := Real.exp_le_exp.mpr (by nlinarith only [hxx.2,hd])
    rw [show Real.exp (d*x)*Real.cos (2*Real.pi*x)*(n/(n+x))-
      Real.exp (d*x)*Real.cos (2*Real.pi*x)=
      Real.exp (d*x)*Real.cos (2*Real.pi*x)*(n/(n+x)-1) by ring,
      Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _≤Real.exp d*1*(1/n) := by
        gcongr
        exact Real.abs_cos_le_one _
      _=_ := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

end RWZ
