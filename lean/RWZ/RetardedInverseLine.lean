import RWZ.RetardedInverseFrequency

namespace RWZ.RetardedInverse
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

noncomputable def lineS (c ξ : ℝ) : ℂ := (c:ℂ)-Complex.I*(ξ:ℂ)

theorem lineS_re (c ξ : ℝ) : (lineS c ξ).re=c := by simp [lineS,Complex.mul_re]
theorem lineS_im (c ξ : ℝ) : (lineS c ξ).im= -ξ := by simp [lineS,Complex.mul_im]
theorem lineS_norm_sq (c ξ : ℝ) : ‖lineS c ξ‖^2=c^2+ξ^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,lineS_re,lineS_im]
  ring

theorem lineS_nonzero {c : ℝ} (hc : 0<c) (ξ : ℝ) : lineS c ξ≠0 := by
  intro h
  have he := congrArg Complex.re h
  rw [lineS_re] at he
  simp only [Complex.zero_re] at he
  linarith

noncomputable def lineKernel (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (ξ X Y : ℝ) : ℂ :=
  upperPhysicalKernel p ell hell (lineS c ξ) (by simpa only [lineS_re] using hc) X Y

noncomputable def lineRemainder (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y ξ : ℝ) : ℂ :=
  lineKernel p ell hell c hc ξ X Y-freeKernel (Complex.I*lineS c ξ) X Y

theorem lineS_continuous (c : ℝ) : Continuous (lineS c) := by unfold lineS;fun_prop

theorem actual_line_kernel_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y : ℝ) :
    Continuous (fun ξ=>lineKernel p ell hell c hc ξ X Y) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  have ha := Volt.Hol.physical_quotient_analytic p ell hell X Y (lineS c ξ)
    (by change 0<(lineS c ξ).re;rw [lineS_re];exact hc)
  have hh := ha.continuousAt.comp (lineS_continuous c).continuousAt
  exact hh

theorem actual_line_remainder_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y : ℝ) : Continuous (lineRemainder p ell hell c hc X Y) := by
  have hf : Continuous (fun ξ=>freeKernel (Complex.I*lineS c ξ) X Y) := by
    unfold freeKernel
    apply Continuous.div (by unfold lineS;fun_prop) (by unfold lineS;fun_prop)
    intro ξ
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (mul_ne_zero Complex.I_ne_zero (lineS_nonzero hc ξ))
  exact (actual_line_kernel_continuous p ell hell c hc X Y).sub hf

/-- Actual high-Bromwich-frequency remainder with an automatic physical
cutoff, one frequency power beyond the free kernel. -/
theorem actual_line_remainder_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y ξ : ℝ)
    (hξ : potentialMass (physicalPotential p ell)+1≤|ξ|) :
    ‖lineRemainder p ell hell c hc X Y ξ‖≤
      (potentialMass (physicalPotential p ell)/2)/(c^2+ξ^2) := by
  have hQ : 0≤potentialMass (physicalPotential p ell) := integral_nonneg fun x=>abs_nonneg _
  have him := Complex.abs_im_le_norm (lineS c ξ)
  rw [lineS_im,abs_neg] at him
  have hqn : potentialMass (physicalPotential p ell)≤‖lineS c ξ‖ := by linarith
  have hs : 0<(lineS c ξ).re := by simpa only [lineS_re] using hc
  have hb := actual_upper_remainder_quadratic p ell hell hs hqn X Y
  change ‖lineRemainder p ell hell c hc X Y ξ‖≤_ at hb
  rw [lineS_re] at hb
  have he : Real.exp (-c*|X-Y|)≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))
  calc
    _≤Real.exp (-c*|X-Y|)*potentialMass (physicalPotential p ell)/(2*‖lineS c ξ‖^2) := hb
    _≤potentialMass (physicalPotential p ell)/(2*‖lineS c ξ‖^2) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hQ he) (by positivity)
    _=_ := by rw [lineS_norm_sq,div_div]

end RWZ.RetardedInverse
