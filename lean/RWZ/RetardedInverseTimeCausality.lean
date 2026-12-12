import RWZ.RetardedInverseTimeActual
import RWZ.RetardedInverseTimeLorentz

namespace RWZ.RetardedInverseTime
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology
set_option maxHeartbeats 2000000

/-- Exact sharp whole-line bound after free subtraction. b>=Q clears the
Born ratio at EVERY xi, and no finite real-frequency cutoff is used. -/
theorem actual_high_line_bound (p:Parity) (ell:ℕ) (hell:2≤ell)
    (b:ℝ) (hb:0<b) (hq:potentialMass (physicalPotential p ell)≤b) (X Y T:ℝ) :
    ‖RetardedInverse.remainderIFT p ell hell b hb X Y T‖≤
      potentialMass (physicalPotential p ell)/(4*b)*Real.exp (b*(T-|X-Y|)) := by
  let Q:=potentialMass (physicalPotential p ell)
  have hQ:0≤Q := integral_nonneg (fun x=>abs_nonneg _)
  let A:=Real.exp (-b*|X-Y|)*Q/2
  have hA:0≤A := by dsimp [A];positivity
  have hi := (lorentz_integrable hb).const_mul A
  have hpoint (ξ:ℝ) : ‖RetardedInverse.modulatedRemainder p ell hell b hb X Y T ξ‖≤
      A*(b^2+ξ^2)⁻¹ := by
    rw [RetardedInverse.modulated_remainder_norm]
    have hs:0<(RetardedInverse.lineS b ξ).re := by rw [RetardedInverse.lineS_re];exact hb
    have hn:b≤‖RetardedInverse.lineS b ξ‖ := by
      simpa only [RetardedInverse.lineS_re] using Complex.re_le_norm (RetardedInverse.lineS b ξ)
    have hh:=RetardedInverse.actual_upper_remainder_quadratic p ell hell hs (hq.trans hn) X Y
    change ‖RetardedInverse.lineRemainder p ell hell b hb X Y ξ‖≤_ at hh
    rw [RetardedInverse.lineS_re,RetardedInverse.lineS_norm_sq] at hh
    apply hh.trans_eq
    dsimp [A,Q]
    field_simp [show b^2+ξ^2≠0 by positivity]
    <;> ring
  have hint : ‖∫ ξ:ℝ,RetardedInverse.modulatedRemainder p ell hell b hb X Y T ξ‖≤A*(Real.pi/b) := by
    calc
      _≤∫ ξ:ℝ,‖RetardedInverse.modulatedRemainder p ell hell b hb X Y T ξ‖ := norm_integral_le_integral_norm _
      _≤∫ ξ:ℝ,A*(b^2+ξ^2)⁻¹ := integral_mono
        (RetardedInverse.actual_modulated_remainder_integrable p ell hell b hb X Y T).norm hi hpoint
      _=_ := by rw [integral_const_mul,lorentz_integral hb]
  unfold RetardedInverse.remainderIFT
  rw [norm_mul,norm_div,Complex.norm_exp]
  have hden:‖(2*Real.pi:ℂ)‖=2*Real.pi := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hden]
  have hmul:=mul_le_mul_of_nonneg_left hint (by positivity : 0≤Real.exp (b*T)/(2*Real.pi))
  apply hmul.trans_eq
  have he:Real.exp (b*T)*Real.exp (-b*|X-Y|)=Real.exp (b*(T-|X-Y|)) := by
    rw [←Real.exp_add];congr 1;ring
  dsimp [A,Q]
  rw [←he]
  field_simp [hb.ne',Real.pi_ne_zero]
  <;> ring

/-- Actual remainder is zero strictly before its geometric front.
The full-line shift is already proved from genuine rectangles. -/
theorem actual_remainder_before_front (p:Parity) (ell:ℕ) (hell:2≤ell)
    (c:ℝ) (hc:0<c) (X Y T:ℝ) (hT:T < |X-Y|) :
    RetardedInverse.remainderIFT p ell hell c hc X Y T=0 := by
  let Q:=potentialMass (physicalPotential p ell)
  have hQ:0≤Q := integral_nonneg (fun x=>abs_nonneg _)
  let b:=fun n:ℕ => Q+1+(n:ℝ)
  have hb (n:ℕ) : 0<b n := by dsimp [b];positivity
  have hqb (n:ℕ) : Q≤b n := by
    have hn:0≤(n:ℝ) := by positivity
    dsimp [b]
    linarith
  have hbt:Tendsto b atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro A
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop).eventually (eventually_ge_atTop (A-Q-1))] with n hn
    dsimp [b]
    linarith
  have hexp:Tendsto (fun n:ℕ => Real.exp (b n*(T-|X-Y|))) atTop (𝓝 0) := by
    have hneg:Tendsto (fun n:ℕ => b n*(|X-Y|-T)) atTop atTop :=
      hbt.atTop_mul_const (by linarith)
    have h:=Real.tendsto_exp_neg_atTop_nhds_zero.comp hneg
    convert h using 1
    funext n;congr 1;ring
  have hbound:Tendsto (fun n:ℕ => Q/(4*b n)*Real.exp (b n*(T-|X-Y|))) atTop (𝓝 0) := by
    have hinv:=tendsto_inv_atTop_zero.comp hbt
    have hr:=((hinv.const_mul (Q/4)).mul hexp)
    simpa [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using hr
  have hactual (n:ℕ) :
      ‖RetardedInverse.remainderIFT p ell hell c hc X Y T‖≤Q/(4*b n)*Real.exp (b n*(T-|X-Y|)) := by
    rw [actual_remainder_IFT_shift p ell hell c hc (b n) (hb n) X Y T]
    exact actual_high_line_bound p ell hell (b n) (hb n) (hqb n) X Y T
  have hz:Tendsto (fun _:ℕ=>‖RetardedInverse.remainderIFT p ell hell c hc X Y T‖) atTop (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) hactual hbound
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz)

/-- Canonical actual continuous remainder time family for the weak-source
consumer. Independence from every positive Bromwich line is proved below. -/
noncomputable def remainderTime (p:Parity) (ell:ℕ) (hell:2≤ell) (X Y T:ℝ) : ℂ :=
  RetardedInverse.remainderIFT p ell hell 1 (by norm_num) X Y T

/-- Front value is deliberately assigned zero; no equality-front theorem
is needed. The radial source convention gives the negative free step. -/
noncomputable def timeKernel (p:Parity) (ell:ℕ) (hell:2≤ell) (X Y T:ℝ) : ℂ :=
  (if |X-Y|<T then (-1/2:ℂ) else 0)+remainderTime p ell hell X Y T

theorem remainderTime_line (p:Parity) (ell:ℕ) (hell:2≤ell)
    (c:ℝ) (hc:0<c) (X Y T:ℝ) :
    remainderTime p ell hell X Y T=RetardedInverse.remainderIFT p ell hell c hc X Y T :=
  actual_remainder_IFT_shift p ell hell 1 (by norm_num) c hc X Y T

theorem remainderTime_continuous (p:Parity) (ell:ℕ) (hell:2≤ell) (X Y:ℝ) :
    Continuous (remainderTime p ell hell X Y) :=
  RetardedInverse.actual_remainder_IFT_continuous p ell hell 1 (by norm_num) X Y

/-- Strict actual retarded front, all finite X,Y and both RW/Z parities.
No source, causality or contour-shift conclusion is a physical premise. -/
theorem actual_time_before_front (p:Parity) (ell:ℕ) (hell:2≤ell)
    (X Y T:ℝ) (hT:T < |X-Y|) : timeKernel p ell hell X Y T=0 := by
  rw [timeKernel,if_neg (by linarith : ¬|X-Y|<T)]
  exact zero_add _ |>.trans (actual_remainder_before_front p ell hell 1 (by norm_num) X Y T hT)

/-- Actual physical consumer, with only physical ell and strict time domain. -/
theorem actual_negative_time (p:Parity) (ell:ℕ) (hell:2≤ell)
    (X Y T:ℝ) (hT:T<0) : timeKernel p ell hell X Y T=0 :=
  actual_time_before_front p ell hell X Y T (hT.trans_le (abs_nonneg _))

theorem actual_after_front (p:Parity) (ell:ℕ) (hell:2≤ell)
    (X Y T:ℝ) (hT:|X-Y|<T) : timeKernel p ell hell X Y T=
      (-1/2:ℂ)+remainderTime p ell hell X Y T := by
  simp only [timeKernel,if_pos hT]

/-- Frozen actual time family on any positive Bromwich line, suitable for
Helmholtz's separate Weak* test/Fubini/Fourier consumer. -/
theorem timeKernel_line (p:Parity) (ell:ℕ) (hell:2≤ell)
    (c:ℝ) (hc:0<c) (X Y T:ℝ) : timeKernel p ell hell X Y T=
      (if |X-Y|<T then (-1/2:ℂ) else 0)+
        RetardedInverse.remainderIFT p ell hell c hc X Y T := by
  rw [timeKernel,remainderTime_line p ell hell c hc]

end RWZ.RetardedInverseTime
