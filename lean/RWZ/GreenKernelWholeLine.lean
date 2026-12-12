import RWZ.GreenKernelIntegral
import RWZ.ComplexHorizonClassical
import RWZ.BornEquation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Normed.Group.Bounded

/-! Whole-line exhaustion and the free-operator endpoint terms.
These extend the existing finite integral/FTC API; neither the whole-line
kernel identification nor a kernel estimate is an input.
-/
namespace RWZ.GreenKernel
open Set Filter MeasureTheory
open scoped Topology

theorem symmetric_integral_tendsto {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ t in -R..R, g t) atTop (𝓝 (∫ t, g t)) :=
  intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id

theorem finiteKernelIntegral_tendsto {A : ℝ → ℂ}
    (H U : ClassicalSolution A) (f : ℝ → ℂ) (x : ℝ)
    (hi : Integrable (fun t => radialKernel H U x t * f t)) :
    Tendsto (fun R : ℝ => finiteKernelIntegral H U f (-R) R x) atTop
      (𝓝 (∫ t, radialKernel H U x t * f t)) :=
  symmetric_integral_tendsto hi

noncomputable def leftTrace (z : ℂ) (f fp : ℝ → ℂ) (x a : ℝ) : ℂ :=
  Complex.exp (z * ((a-x : ℝ) : ℂ)) * (fp a - z * f a)

noncomputable def rightTrace (z : ℂ) (f fp : ℝ → ℂ) (x b : ℝ) : ℂ :=
  Complex.exp (z * ((x-b : ℝ) : ℂ)) * (fp b + z * f b)

theorem leftTrace_atBot {z : ℂ} (hz : 0 < z.re) {f fp : ℝ → ℂ} (x : ℝ)
    (hf : Tendsto f atBot (𝓝 0)) (hfp : Tendsto fp atBot (𝓝 0)) :
    Tendsto (leftTrace z f fp x) atBot (𝓝 0) := by
  have he : Tendsto (fun a : ℝ => Complex.exp (z*((a-x:ℝ):ℂ))) atBot (𝓝 0) := by
    have ht := (RWZ.complex_horizon_exp_atBot hz).mul_const
      (Complex.exp (-z*(x:ℂ)))
    simp only [zero_mul] at ht
    apply ht.congr' (Eventually.of_forall (fun a => ?_))
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simpa only [leftTrace, mul_zero, sub_zero] using he.mul (hfp.sub (hf.const_mul z))

theorem rightTrace_atTop {z : ℂ} (hz : 0 < z.re) {f fp : ℝ → ℂ} (x : ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (hfp : Tendsto fp atTop (𝓝 0)) :
    Tendsto (rightTrace z f fp x) atTop (𝓝 0) := by
  have he : Tendsto (fun b : ℝ => Complex.exp (z*((x-b:ℝ):ℂ))) atTop (𝓝 0) := by
    have ht := ((RWZ.complex_horizon_exp_atBot hz).comp
      tendsto_neg_atTop_atBot).const_mul (Complex.exp (z*(x:ℂ)))
    simp only [mul_zero] at ht
    apply ht.congr' (Eventually.of_forall (fun b => ?_))
    simp only [Function.comp_def]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simpa only [rightTrace, mul_zero, add_zero] using he.mul (hfp.add (hf.const_mul z))

theorem leftTrace_hasDeriv {z : ℂ} {V : ℝ → ℝ} {f fp : ℝ → ℂ}
    (hfd : ∀ t, HasDerivAt f (fp t) t)
    (hfpd : ∀ t, HasDerivAt fp ((z^2+(V t:ℂ))*f t) t) (x t : ℝ) :
    HasDerivAt (leftTrace z f fp x)
      (Complex.exp (z*((t-x:ℝ):ℂ)) * (V t:ℂ) * f t) t := by
  have he := ((RWZ.complex_horizon_exp_derivative z (t-x)).scomp t
    ((hasDerivAt_id t).sub_const x))
  convert he.mul ((hfpd t).sub ((hfd t).const_mul z)) using 1
  dsimp [leftTrace]
  ring

theorem rightTrace_hasDeriv {z : ℂ} {V : ℝ → ℝ} {f fp : ℝ → ℂ}
    (hfd : ∀ t, HasDerivAt f (fp t) t)
    (hfpd : ∀ t, HasDerivAt fp ((z^2+(V t:ℂ))*f t) t) (x t : ℝ) :
    HasDerivAt (rightTrace z f fp x)
      (Complex.exp (z*((x-t:ℝ):ℂ)) * (V t:ℂ) * f t) t := by
  have he := ((RWZ.complex_horizon_exp_derivative z (x-t)).scomp t
    ((hasDerivAt_const t x).sub (hasDerivAt_id t)))
  convert he.mul ((hfpd t).add ((hfd t).const_mul z)) using 1
  dsimp [rightTrace]
  norm_num
  ring

theorem freeKernel_i (z : ℂ) (x t : ℝ) :
    freeKernel (Complex.I*z) x t =
      Complex.exp (-z*(|x-t|:ℝ)) / (-2*z) := by
  have hi : Complex.I*(Complex.I*z) = -z := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  unfold freeKernel
  rw [mul_assoc (2:ℂ) Complex.I (Complex.I*z), hi]
  congr 1
  ring

theorem freeKernel_i_left (z : ℂ) {x t : ℝ} (ht : t ≤ x) :
    freeKernel (Complex.I*z) x t =
      Complex.exp (z*((t-x:ℝ):ℂ)) / (-2*z) := by
  rw [freeKernel_i, abs_of_nonneg (sub_nonneg.mpr ht)]
  congr 2
  push_cast
  ring

theorem freeKernel_i_right (z : ℂ) {x t : ℝ} (ht : x ≤ t) :
    freeKernel (Complex.I*z) x t =
      Complex.exp (z*((x-t:ℝ):ℂ)) / (-2*z) := by
  rw [freeKernel_i, abs_of_nonpos (sub_nonpos.mpr ht)]
  congr 2
  push_cast
  ring

/-- The finite free Green representation retains both endpoint terms.
The actual ODE is its only differential input. -/
theorem finite_free_representation {z : ℂ} (hz : z ≠ 0)
    {V : ℝ → ℝ} (hVc : Continuous V) {f fp : ℝ → ℂ}
    (hfd : ∀ t, HasDerivAt f (fp t) t)
    (hfpd : ∀ t, HasDerivAt fp ((z^2+(V t:ℂ))*f t) t)
    {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    f x = (∫ t in a..b, freeKernel (Complex.I*z) x t*(V t:ℂ)*f t) +
      (leftTrace z f fp x a - rightTrace z f fp x b)/(-2*z) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hfd t).continuousAt)
  have hsrc : Continuous (fun t => (V t:ℂ)*f t) :=
    (Complex.continuous_ofReal.comp hVc).mul hc
  have hLcont : Continuous
      (fun t : ℝ => Complex.exp (z*((t-x:ℝ):ℂ))*(V t:ℂ)*f t) := by fun_prop
  have hRcont : Continuous
      (fun t : ℝ => Complex.exp (z*((x-t:ℝ):ℂ))*(V t:ℂ)*f t) := by fun_prop
  have hL : (∫ t in a..x, freeKernel (Complex.I*z) x t*(V t:ℂ)*f t) =
      (leftTrace z f fp x x-leftTrace z f fp x a)/(-2*z) := by
    calc
      _ = ∫ t in a..x,
          (Complex.exp (z*((t-x:ℝ):ℂ))*(V t:ℂ)*f t)/(-2*z) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le ha] at ht
        dsimp only
        rw [freeKernel_i_left z ht.2]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => leftTrace_hasDeriv hfd hfpd x t) (hLcont.intervalIntegrable a x)]
  have hR : (∫ t in x..b, freeKernel (Complex.I*z) x t*(V t:ℂ)*f t) =
      (rightTrace z f fp x b-rightTrace z f fp x x)/(-2*z) := by
    calc
      _ = ∫ t in x..b,
          (Complex.exp (z*((x-t:ℝ):ℂ))*(V t:ℂ)*f t)/(-2*z) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hb] at ht
        dsimp only
        rw [freeKernel_i_right z ht.1]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => rightTrace_hasDeriv hfd hfpd x t) (hRcont.intervalIntegrable x b)]
  have hcont : Continuous (fun t => freeKernel (Complex.I*z) x t*(V t:ℂ)*f t) := by
    unfold freeKernel
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a x) (hcont.intervalIntegrable x b), hL, hR]
  simp only [leftTrace, rightTrace, sub_self, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul]
  field_simp
  ring

theorem continuous_decay_bounded {f : ℝ → ℂ} (hf : Continuous f)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖f x‖ ≤ B := by
  have hbn : Tendsto (fun x => ‖f x‖) atBot (𝓝 0) := by simpa using hbot.norm
  have htn : Tendsto (fun x => ‖f x‖) atTop (𝓝 0) := by simpa using htop.norm
  obtain ⟨a,ha⟩ := eventually_atBot.1
    (hbn.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))
  obtain ⟨b,hb⟩ := eventually_atTop.1
    (htn.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ≤ a
  · exact (ha x hx).le.trans (le_max_left _ _)
  by_cases hxb : b ≤ x
  · exact (hb x hxb).le.trans (le_max_left _ _)
  exact (hC x ⟨(not_le.mp hx).le,(not_le.mp hxb).le⟩).trans (le_max_right _ _)

theorem freeKernel_bound {k : ℂ} (hk : 0 ≤ k.im) (x t : ℝ) :
    ‖freeKernel k x t‖ ≤ 1/(2*‖k‖) := by
  rw [free_kernel_norm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (abs_nonneg _)

/-- Generic bounded-source estimate. B is a bound on the supplied source
function; no bound on a constructed Green kernel is assumed here. -/
theorem bounded_born_operator {k : ℂ} (hk : 0 ≤ k.im) {V : ℝ → ℝ}
    (hV : Integrable V) {f : ℝ → ℂ} (hf : Continuous f) {B : ℝ}
    (_hB : 0 ≤ B) (hb : ∀ t, ‖f t‖ ≤ B) (x : ℝ) :
    Integrable (fun t => freeKernel k x t*(V t:ℂ)*f t) ∧
      ‖∫ t, freeKernel k x t*(V t:ℂ)*f t‖ ≤ (potentialMass V/(2*‖k‖))*B := by
  have hi : Integrable (fun t => (1/(2*‖k‖))*|V t| * B) :=
    (hV.abs.const_mul _).mul_const B
  have hbd (t : ℝ) : ‖freeKernel k x t*(V t:ℂ)*f t‖ ≤
      (1/(2*‖k‖))*|V t| * B := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (freeKernel_bound hk x t) (abs_nonneg _))
      (hb t) (norm_nonneg _) (by positivity)
  have hfi : Integrable (fun t => freeKernel k x t*(V t:ℂ)*f t) :=
    hi.mono' (born_measurable k x hV hf) (Eventually.of_forall hbd)
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ t, ‖freeKernel k x t*(V t:ℂ)*f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (1/(2*‖k‖))*|V t| * B := integral_mono hfi.norm hi hbd
    _ = _ := by rw [integral_mul_const, integral_const_mul]; unfold potentialMass; ring

/-- Derived Lippmann--Schwinger equation for a classical homogeneous
solution whose full state decays at both ends. -/
theorem decaying_ode_integral_equation {z : ℂ} (hz : 0 < z.re)
    {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) {f fp : ℝ → ℂ}
    (hfd : ∀ t, HasDerivAt f (fp t) t)
    (hfpd : ∀ t, HasDerivAt fp ((z^2+(V t:ℂ))*f t) t)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0))
    (hpbot : Tendsto fp atBot (𝓝 0)) (hptop : Tendsto fp atTop (𝓝 0)) (x : ℝ) :
    f x = ∫ t, freeKernel (Complex.I*z) x t*(V t:ℂ)*f t := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hfd t).continuousAt)
  obtain ⟨B,hB,hb⟩ := continuous_decay_bounded hc hbot htop
  have hk : 0 ≤ (Complex.I*z).im := by simpa using hz.le
  have hi := (bounded_born_operator hk hV hc hB.le hb x).1
  have hl := ((leftTrace_atBot hz x hbot hpbot).comp
    tendsto_neg_atTop_atBot).sub (rightTrace_atTop hz x htop hptop)
  have ht := (symmetric_integral_tendsto hi).add (hl.div_const (-2*z))
  simp only [sub_zero, zero_div, add_zero] at ht
  have hg : Tendsto (fun _ : ℝ => f x) atTop
      (𝓝 (∫ t, freeKernel (Complex.I*z) x t*(V t:ℂ)*f t)) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (|x|+1)] with R hR
    have hx := abs_le.mp (show |x| ≤ R from by linarith)
    exact (finite_free_representation hz0 hVc hfd hfpd
      (show -R ≤ x by linarith [hx.1]) hx.2).symm
  exact tendsto_nhds_unique tendsto_const_nhds hg

/-- Uniqueness in the bounded class for the homogeneous integral equation.
This helper is applied below only after deriving that equation from the ODE. -/
theorem bounded_fixedPoint_zero {k : ℂ} (hk : 0 ≤ k.im) {V : ℝ → ℝ}
    (hV : Integrable V) (hs : potentialMass V < 2*‖k‖)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∃ B : ℝ, ∀ t, ‖f t‖ ≤ B)
    (he : ∀ x, f x = ∫ t, freeKernel k x t*(V t:ℂ)*f t) : f = 0 := by
  let S := Set.range (fun x => ‖f x‖)
  obtain ⟨B,hB⟩ := hb
  have hS : BddAbove S := ⟨B,by rintro _ ⟨t,rfl⟩; exact hB t⟩
  have hSne : S.Nonempty := ⟨‖f 0‖,⟨0,rfl⟩⟩
  let M := sSup S
  have hm (t : ℝ) : ‖f t‖ ≤ M := le_csSup hS ⟨t,rfl⟩
  have hm0 : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hden : 0 < 2*‖k‖ := lt_of_le_of_lt
    (integral_nonneg (fun t => abs_nonneg (V t))) hs
  have hr : potentialMass V/(2*‖k‖) < 1 := (div_lt_one hden).2 hs
  have hMm : M ≤ (potentialMass V/(2*‖k‖))*M := by
    apply csSup_le hSne
    rintro _ ⟨t,rfl⟩
    change ‖f t‖ ≤ _
    rw [he t]
    exact (bounded_born_operator hk hV hf hm0 hm t).2
  have hMzero : M ≤ 0 := by nlinarith
  funext t
  exact norm_eq_zero.mp (le_antisymm ((hm t).trans hMzero) (norm_nonneg _))

theorem decaying_ode_zero {z : ℂ} (hz : 0 < z.re)
    {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < 2*‖z‖) {f fp : ℝ → ℂ}
    (hfd : ∀ t, HasDerivAt f (fp t) t)
    (hfpd : ∀ t, HasDerivAt fp ((z^2+(V t:ℂ))*f t) t)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0))
    (hpbot : Tendsto fp atBot (𝓝 0)) (hptop : Tendsto fp atTop (𝓝 0)) :
    f = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hfd t).continuousAt)
  obtain ⟨B,_,hB⟩ := continuous_decay_bounded hc hbot htop
  apply bounded_fixedPoint_zero (k:=Complex.I*z) (by simpa using hz.le) hV
    (by simpa [norm_mul] using hs) hc ⟨B,hB⟩
  exact decaying_ode_integral_equation hz hV hVc hfd hfpd hbot htop hpbot hptop

/-- Nonzero W is a consequence of the ODE, small L1 mass, opposite endpoint
decay and nontriviality. It is not a physical input to this theorem. -/
theorem denominator_ne_zero_of_decay {z : ℂ} (hz : 0 < z.re)
    {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < 2*‖z‖)
    (H U : ClassicalSolution (fun x => z^2+(V x:ℂ)))
    (hH : ∃ x, H.value x ≠ 0) (hU : ∃ x, U.value x ≠ 0)
    (hHbot : Tendsto H.value atBot (𝓝 0))
    (hHpbot : Tendsto (deriv H.value) atBot (𝓝 0))
    (hUtop : Tendsto U.value atTop (𝓝 0))
    (hUptop : Tendsto (deriv U.value) atTop (𝓝 0)) :
    denominator H U ≠ 0 := by
  intro hW
  obtain ⟨x0,hU0⟩ := hU
  let c := H.value x0/U.value x0
  let g : ℝ → ℂ := fun x => c*U.value x
  have hgd' (x : ℝ) : HasDerivAt g (c*deriv U.value x) x :=
    (U.hasDeriv_value x).const_mul c
  have hgd (x : ℝ) : HasDerivAt g (deriv g x) x := by
    rw [(hgd' x).deriv]
    exact hgd' x
  have hgdd (x : ℝ) : HasDerivAt (deriv g) ((z^2+(V x:ℂ))*g x) x := by
    rw [show deriv g = fun t => c*deriv U.value t from funext (fun t => (hgd' t).deriv)]
    convert (U.hasDeriv_first x).const_mul c using 1
    dsimp [g]
    ring
  have h0 : H.value x0 = g x0 := by dsimp [g,c]; field_simp
  have h1 : deriv H.value x0 = deriv g x0 := by
    rw [(hgd' x0).deriv]
    have hw := wronskianAt_eq_denominator H U x0
    rw [hW] at hw
    dsimp [wronskianAt, RWZ.wronskian] at hw
    dsimp [c]
    field_simp
    linear_combination -hw
  have he : H.value = g := RWZ.complex_scalar_ode_initial_unique (by fun_prop)
    H.hasDeriv_value H.hasDeriv_first hgd hgdd x0 h0 h1
  have hpt : deriv H.value = fun x => c*deriv U.value x := by
    rw [he]
    exact funext (fun x => (hgd' x).deriv)
  have hHt : Tendsto H.value atTop (𝓝 0) := by
    rw [he]
    simpa only [mul_zero] using hUtop.const_mul c
  have hHpt : Tendsto (deriv H.value) atTop (𝓝 0) := by
    rw [hpt]
    simpa only [mul_zero] using hUptop.const_mul c
  have hzero := decaying_ode_zero hz hV hVc hs
    H.hasDeriv_value H.hasDeriv_first hHbot hHt hHpbot hHpt
  obtain ⟨x,hx⟩ := hH
  exact hx (congrFun hzero x)

end RWZ.GreenKernel

#print axioms RWZ.GreenKernel.decaying_ode_integral_equation
#print axioms RWZ.GreenKernel.decaying_ode_zero
#print axioms RWZ.GreenKernel.denominator_ne_zero_of_decay
