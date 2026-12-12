import RWZ.StaticInfinityGreen
import RWZ.PhysicalUpperKernel
import RWZ.GreenKernelVolterraHolomorphicGreen

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

theorem static_resolvent_kernel_real (s X u : ℝ) :
    complexHorizonKernel (s:ℂ) X u =
      (((1-Real.exp (-2*s*max (X-u) 0))/(2*s):ℝ):ℂ) := by
  have he : -2*(s:ℂ)*(max (X-u) 0:ℝ) = ((-2*s*max (X-u) 0:ℝ):ℂ) := by push_cast; ring
  unfold complexHorizonKernel
  rw [he,←Complex.ofReal_exp]
  push_cast
  rfl

theorem static_resolvent_kernel_positive {s : ℝ} (hs : 0 < s) (X u : ℝ) :
    0 ≤ (complexHorizonKernel (s:ℂ) X u).re ∧
      (complexHorizonKernel (s:ℂ) X u).im = 0 := by
  rw [static_resolvent_kernel_real]
  simp only [Complex.ofReal_re,Complex.ofReal_im,and_true]
  apply div_nonneg _ (by positivity)
  have he := Real.exp_le_one_iff.mpr (show -2*s*max (X-u) 0 ≤ 0 by
    have := le_max_right (X-u) 0
    nlinarith)
  linarith

theorem static_resolvent_term_positive {V : ℝ → ℝ} (hVi : Integrable V)
    (hV : ∀ x, 0 ≤ V x) {s : ℝ} (hs : 0 < s) :
    ∀ n x, 0 ≤ (complexHorizonTerm V (s:ℂ) n x).re ∧
      (complexHorizonTerm V (s:ℂ) n x).im = 0 := by
  intro n
  induction n with
  | zero => intro x; simp [complexHorizonTerm]
  | succ n ih =>
    intro x
    have hi := GreenKernel.Volt.term_integrand_integrable
      (show 0 ≤ (s:ℂ).re by simpa using hs.le) (Complex.ofReal_ne_zero.mpr hs.ne') hVi n x
    simp only [complexHorizonTerm]
    constructor
    · have hr := Complex.reCLM.integral_comp_comm hi
      change (∫ u, (complexHorizonKernel (s:ℂ) x u*(V u:ℂ)*complexHorizonTerm V (s:ℂ) n u).re) = _ at hr
      simp only [Complex.reCLM_apply] at hr
      rw [←hr]
      apply integral_nonneg
      intro u
      simpa only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        (static_resolvent_kernel_positive hs x u).2,(ih u).2,mul_zero,zero_mul,sub_zero] using
        mul_nonneg (mul_nonneg (static_resolvent_kernel_positive hs x u).1 (hV u)) (ih u).1
    · have him := Complex.imCLM.integral_comp_comm hi
      change (∫ u, (complexHorizonKernel (s:ℂ) x u*(V u:ℂ)*complexHorizonTerm V (s:ℂ) n u).im) = _ at him
      simp only [Complex.imCLM_apply] at him
      rw [←him]
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        (static_resolvent_kernel_positive hs x _).2,(ih _).2,mul_zero,zero_mul,add_zero,integral_zero]

theorem static_resolvent_envelope_positive {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    (hV : ∀ x, 0 ≤ V x) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    1 ≤ (complexHorizonEnvelope V (s:ℂ) x).re ∧ (complexHorizonEnvelope V (s:ℂ) x).im = 0 := by
  have hsum := GreenKernel.Volt.envelope_summable (show 0 ≤ (s:ℂ).re by simpa using hs.le)
    (Complex.ofReal_ne_zero.mpr hs.ne') hVi hVc x
  unfold complexHorizonEnvelope
  rw [Complex.re_tsum hsum,Complex.im_tsum hsum]
  constructor
  · have hr := Complex.hasSum_re hsum.hasSum
    rw [hr.summable.tsum_eq_zero_add]
    simp only [complexHorizonTerm,Complex.one_re]
    exact le_add_of_nonneg_right (tsum_nonneg (fun n => (static_resolvent_term_positive hVi hV hs (n+1) x).1))
  · simp only [(static_resolvent_term_positive hVi hV hs _ x).2,tsum_zero]

/-- The real part of the SAME unchanged positive-axis IN series. -/
noncomputable def staticResolventIN (V : ℝ → ℝ) (s x : ℝ) : ℝ := (complexHorizonIN V (s:ℂ) x).re

theorem static_resolvent_in_real {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    (hV : ∀ x, 0 ≤ V x) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    complexHorizonIN V (s:ℂ) x = (staticResolventIN V s x:ℂ) := by
  apply Complex.ext
  · rfl
  · have he : (s:ℂ)*(x:ℂ) = ((s*x:ℝ):ℂ) := by push_cast; rfl
    simp only [staticResolventIN,Complex.ofReal_im,complexHorizonIN,he,
      ←Complex.ofReal_exp,Complex.mul_im,Complex.ofReal_im,
      (static_resolvent_envelope_positive hVi hVc hV hs x).2,mul_zero,zero_mul,add_zero]

theorem static_resolvent_in_lower_exp {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    (hV : ∀ x, 0 ≤ V x) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.exp (s*x) ≤ staticResolventIN V s x := by
  have he : (s:ℂ)*(x:ℂ) = ((s*x:ℝ):ℂ) := by push_cast; rfl
  simp only [staticResolventIN,complexHorizonIN,he,←Complex.ofReal_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (static_resolvent_envelope_positive hVi hVc hV hs x).1

end RWZ
