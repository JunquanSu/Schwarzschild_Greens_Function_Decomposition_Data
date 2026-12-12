import RWZ.RetardedInverseTimeShift
import RWZ.RetardedInverseControls

/-! SAME actual RHP raw quotient, free subtraction and rectangle integrand.
Only frozen Phase1 and established RHP holomorphy are consumed. -/
namespace RWZ.RetardedInverseTime
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology Interval
set_option maxHeartbeats 1800000

/-- Total raw expression for the SAME actual physical quotient. -/
noncomputable def rawKernel (p:Parity) (ell:ℕ) (X Y:ℝ) (s:ℂ) : ℂ :=
  complexHorizonIN (physicalPotential p ell) s (min X Y)*
    complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-(max X Y))/
    RWZ.wronskian (complexHorizonIN (physicalPotential p ell) s 0)
      (deriv (complexHorizonIN (physicalPotential p ell) s) 0)
      (complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-0))
      (deriv (fun Z=>complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-Z)) 0)
noncomputable def rawRemainder (p:Parity) (ell:ℕ) (X Y:ℝ) (s:ℂ) : ℂ :=
  rawKernel p ell X Y s-freeKernel (I*s) X Y
noncomputable def integrand (p:Parity) (ell:ℕ) (X Y T:ℝ) (s:ℂ) : ℂ :=
  Complex.exp (s*(T:ℂ))*rawRemainder p ell X Y s

theorem raw_kernel_actual (p:Parity) (ell:ℕ) (hell:2≤ell)
    {s:ℂ} (hs:0<s.re) (X Y:ℝ) :
    rawKernel p ell X Y s=upperPhysicalKernel p ell hell s hs X Y := rfl

theorem raw_remainder_actual (p:Parity) (ell:ℕ) (hell:2≤ell)
    {s:ℂ} (hs:0<s.re) (X Y:ℝ) :
    rawRemainder p ell X Y s=upperPhysicalKernel p ell hell s hs X Y-freeKernel (I*s) X Y := rfl

theorem integrand_analytic (p:Parity) (ell:ℕ) (hell:2≤ell) (X Y T:ℝ) :
    AnalyticOnNhd ℂ (integrand p ell X Y T) {s:ℂ | 0<s.re} := by
  intro s hs
  have hk := GreenKernel.Volt.Hol.physical_quotient_analytic p ell hell X Y s hs
  have hn : s≠0 := by intro h; simp [h] at hs
  have hf : AnalyticAt ℂ (fun z=>freeKernel (I*z) X Y) s := by
    unfold freeKernel
    exact (by fun_prop : AnalyticAt ℂ (fun z:ℂ=>Complex.exp (I*(I*z)*|X-Y|)) s).div
      (by fun_prop) (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (mul_ne_zero I_ne_zero hn))
  exact (by fun_prop : AnalyticAt ℂ (fun z:ℂ=>Complex.exp (z*(T:ℂ))) s).mul (hk.sub hf)

/-- Exact line dictionary, including the full exp(cT) factor. -/
theorem integrand_line (p:Parity) (ell:ℕ) (hell:2≤ell)
    (c:ℝ) (hc:0<c) (X Y T ξ:ℝ) :
    integrand p ell X Y T (lineS c ξ)=Complex.exp ((c*T:ℝ):ℂ)*
      RetardedInverse.modulatedRemainder p ell hell c hc X Y T ξ := by
  have he : lineS c ξ*(T:ℂ)=(c*T:ℝ)+(-I*(ξ:ℂ)*(T:ℂ)) := by
    dsimp [lineS];push_cast;ring
  rw [integrand,he,Complex.exp_add]
  change _ = Complex.exp ((c*T:ℝ):ℂ)*(Complex.exp (-I*(ξ:ℂ)*(T:ℂ))*rawRemainder p ell X Y (lineS c ξ))
  ring

theorem integrand_line_integrable (p:Parity) (ell:ℕ) (hell:2≤ell)
    (c:ℝ) (hc:0<c) (X Y T:ℝ) :
    Integrable (fun ξ=>integrand p ell X Y T (lineS c ξ)) := by
  simp_rw [integrand_line p ell hell c hc]
  exact (RetardedInverse.actual_modulated_remainder_integrable p ell hell c hc X Y T).const_mul _

/-- A real affine function on a genuine closed interval is bounded by
its endpoint maximum, including either sign of T and either endpoint order. -/
theorem affine_endpoint {c b x T:ℝ} (hx:x∈uIcc c b) :
    x*T≤max (c*T) (b*T) := by
  rcases le_total c b with hcb|hbc
  · rw [uIcc_of_le hcb] at hx
    rcases le_total 0 T with hT|hT
    · exact (mul_le_mul_of_nonneg_right hx.2 hT).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx.1 hT).trans (le_max_left _ _)
  · rw [uIcc_of_ge hbc] at hx
    rcases le_total 0 T with hT|hT
    · exact (mul_le_mul_of_nonneg_right hx.2 hT).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonpos_right hx.1 hT).trans (le_max_right _ _)

/-- Actual strip estimate. No desired error or side-vanishing input:
the frozen physical quadratic remainder bound supplies the R^-2. -/
theorem actual_strip_bound (p:Parity) (ell:ℕ) (hell:2≤ell)
    {c b:ℝ} (hc:0<c) (hb:0<b) (X Y T:ℝ) :
    ∃ K:ℝ, ∀ᶠ R:ℝ in atTop, ∀ x∈uIcc c b,
      ‖integrand p ell X Y T ((x:ℂ)+(R:ℂ)*I)‖≤K/R^2 ∧
      ‖integrand p ell X Y T ((x:ℂ)-(R:ℂ)*I)‖≤K/R^2 := by
  let Q:=potentialMass (physicalPotential p ell)
  have hQ:0≤Q := integral_nonneg (fun x=>abs_nonneg _)
  refine ⟨Real.exp (max (c*T) (b*T))*Q/2,?_⟩
  filter_upwards [eventually_ge_atTop (Q+1)] with R hR x hx
  have hR0:0<R := by linarith
  have hx0:0<x := lt_of_lt_of_le (lt_min hc hb) hx.1
  have hpoint (s:ℂ) (hs:s.re=x) (hi:|s.im|=R) :
      ‖integrand p ell X Y T s‖≤(Real.exp (max (c*T) (b*T))*Q/2)/R^2 := by
    have hs0:0<s.re := by rw [hs];exact hx0
    have hnorm:R≤‖s‖ := by rw [←hi];exact Complex.abs_im_le_norm s
    have hqn:Q≤‖s‖ := by linarith
    have hd:=RetardedInverse.actual_upper_remainder_quadratic p ell hell hs0 hqn X Y
    rw [←raw_remainder_actual p ell hell hs0] at hd
    have he:Real.exp (-s.re*|X-Y|)≤1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    have hexp:‖Complex.exp (s*(T:ℂ))‖≤Real.exp (max (c*T) (b*T)) := by
      rw [Complex.norm_exp]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hs]
      exact Real.exp_le_exp.mpr (affine_endpoint hx)
    have hres:‖rawRemainder p ell X Y s‖≤Q/(2*R^2) := by
      apply hd.trans
      calc
        _≤Q/(2*‖s‖^2) := div_le_div_of_nonneg_right (mul_le_of_le_one_left hQ he) (by positivity)
        _≤Q/(2*R^2) := div_le_div_of_nonneg_left hQ (by positivity)
          (by nlinarith [norm_nonneg s])
    rw [integrand,norm_mul]
    have hh:=mul_le_mul hexp hres (norm_nonneg _) (Real.exp_pos _).le
    apply hh.trans_eq
    ring
  constructor
  · apply hpoint _ (by simp [Complex.mul_re])
    simp [Complex.mul_im,abs_of_pos hR0]
  · apply hpoint _ (by simp [Complex.mul_re])
    simp [Complex.mul_im,abs_of_pos hR0]

/-- ACTUAL full-line Bromwich remainder independence for any positive
c,b, all finite real X,Y,T. No contour-shift or causality premise. -/
theorem actual_remainder_IFT_shift (p:Parity) (ell:ℕ) (hell:2≤ell)
    (c:ℝ) (hc:0<c) (b:ℝ) (hb:0<b) (X Y T:ℝ) :
    RetardedInverse.remainderIFT p ell hell c hc X Y T=
      RetardedInverse.remainderIFT p ell hell b hb X Y T := by
  have h:=integral_shift (integrand p ell X Y T) hc hb
    (integrand_analytic p ell hell X Y T).differentiableOn
    (integrand_line_integrable p ell hell c hc X Y T)
    (integrand_line_integrable p ell hell b hb X Y T)
    (actual_strip_bound p ell hell hc hb X Y T)
  simp_rw [integrand_line p ell hell c hc,integrand_line p ell hell b hb,integral_const_mul] at h
  unfold RetardedInverse.remainderIFT
  linear_combination h/(2*Real.pi:ℂ)

end RWZ.RetardedInverseTime
