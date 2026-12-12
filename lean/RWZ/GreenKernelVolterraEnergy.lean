import RWZ.GreenKernelVolterraState
import RWZ.GreenKernelPhysical

/-! A positive-potential energy argument, separate from the old
mass-contraction inverse uniqueness. The real current divides by s, so
its derivative is nonnegative for every Re(s)>0, not just real s.
-/
namespace RWZ.GreenKernel.Volt
open Set Filter MeasureTheory
open scoped Topology

noncomputable def energyCurrent (s : ℂ) (f fp : ℝ → ℂ) (X : ℝ) : ℝ :=
  ((starRingEnd ℂ (f X)*fp X)/s).re

theorem energy_algebra {s : ℂ} (hs0 : s ≠ 0) (f fp : ℂ) (v : ℝ) :
    ((starRingEnd ℂ fp*fp+starRingEnd ℂ f*((s^2+(v:ℂ))*f))/s).re =
      s⁻¹.re*Complex.normSq fp+(s.re+v*s⁻¹.re)*Complex.normSq f := by
  have he : (starRingEnd ℂ fp*fp+starRingEnd ℂ f*((s^2+(v:ℂ))*f))/s =
      s⁻¹*(Complex.normSq fp:ℂ)+(s+(v:ℂ)*s⁻¹)*(Complex.normSq f:ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self]
    field_simp
    ring
  rw [he]
  simp [Complex.add_re,Complex.mul_re]

theorem energy_hasDeriv {s : ℂ} (hs0 : s ≠ 0) {V : ℝ → ℝ} {f fp : ℝ → ℂ}
    (hfd : ∀ X, HasDerivAt f (fp X) X)
    (hfpd : ∀ X, HasDerivAt fp ((s^2+(V X:ℂ))*f X) X) (X : ℝ) :
    HasDerivAt (energyCurrent s f fp)
      (s⁻¹.re*Complex.normSq (fp X)+(s.re+V X*s⁻¹.re)*Complex.normSq (f X)) X := by
  have hc : HasDerivAt (fun t => starRingEnd ℂ (f t)) (starRingEnd ℂ (fp X)) X := by
    exact (Complex.conjCLE:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt X (hfd X)
  have hd := (hc.mul (hfpd X)).div_const s
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt X hd
  convert hr using 1
  exact (energy_algebra hs0 (f X) (fp X) (V X)).symm

theorem energy_tendsto_zero {s : ℂ} {f fp : ℝ → ℂ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0)) (hfp : Tendsto fp l (𝓝 0)) :
    Tendsto (energyCurrent s f fp) l (𝓝 0) := by
  have hc := (Complex.continuous_conj.tendsto 0).comp hf
  have hd := (hc.mul hfp).div_const s
  have hr := (Complex.continuous_re.tendsto 0).comp (by simpa using hd)
  exact hr

theorem positive_decaying_ode_zero {s : ℂ} (hs : 0 < s.re)
    {V : ℝ → ℝ} (hpos : ∀ X, 0 ≤ V X) {f fp : ℝ → ℂ}
    (hfd : ∀ X, HasDerivAt f (fp X) X)
    (hfpd : ∀ X, HasDerivAt fp ((s^2+(V X:ℂ))*f X) X)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0))
    (hpbot : Tendsto fp atBot (𝓝 0)) (hptop : Tendsto fp atTop (𝓝 0)) :
    f = 0 := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hi : 0 < s⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hs (Complex.normSq_pos.mpr hs0)
  have hd := energy_hasDeriv hs0 hfd hfpd
  have hmono : Monotone (energyCurrent s f fp) :=
    monotone_of_hasDerivAt_nonneg hd (fun X => by
      have hV := hpos X
      have hnf := Complex.normSq_nonneg (f X)
      have hnp := Complex.normSq_nonneg (fp X)
      positivity)
  have hb : Tendsto (energyCurrent s f fp) atBot (𝓝 0) := energy_tendsto_zero hbot hpbot
  have ht : Tendsto (energyCurrent s f fp) atTop (𝓝 0) := energy_tendsto_zero htop hptop
  have he (X : ℝ) : energyCurrent s f fp X = 0 := by
    apply le_antisymm
    · apply ge_of_tendsto ht
      filter_upwards [eventually_ge_atTop X] with Y hY
      exact hmono hY
    · apply le_of_tendsto hb
      filter_upwards [eventually_le_atBot X] with Y hY
      exact hmono hY
  have hfun : energyCurrent s f fp = fun _ => 0 := funext he
  funext X
  have hz := (hd X).deriv
  rw [hfun] at hz
  simp only [deriv_const] at hz
  have hnf := Complex.normSq_nonneg (f X)
  have hnp : 0 ≤ s⁻¹.re*Complex.normSq (fp X) :=
    mul_nonneg hi.le (Complex.normSq_nonneg _)
  have hv : 0 ≤ (V X*s⁻¹.re)*Complex.normSq (f X) :=
    mul_nonneg (mul_nonneg (hpos X) hi.le) hnf
  apply Complex.normSq_eq_zero.mp
  nlinarith

/-- Mass-free nonvanishing from positive energy and opposite endpoint
decay. The homogeneous states, rather than any inverse bound, are inputs. -/
theorem positive_denominator_ne_zero {s : ℂ} (hs : 0 < s.re)
    {V : ℝ → ℝ} (hVc : Continuous V) (hpos : ∀ X, 0 ≤ V X)
    (H U : ClassicalSolution (fun X => s^2+(V X:ℂ)))
    (hH : ∃ X, H.value X ≠ 0) (hU : ∃ X, U.value X ≠ 0)
    (hHbot : Tendsto H.value atBot (𝓝 0))
    (hHpbot : Tendsto (deriv H.value) atBot (𝓝 0))
    (hUtop : Tendsto U.value atTop (𝓝 0))
    (hUptop : Tendsto (deriv U.value) atTop (𝓝 0)) :
    denominator H U ≠ 0 := by
  intro hW
  obtain ⟨X0,hU0⟩ := hU
  let c := H.value X0/U.value X0
  let g : ℝ → ℂ := fun X => c*U.value X
  have hgd' (X : ℝ) : HasDerivAt g (c*deriv U.value X) X :=
    (U.hasDeriv_value X).const_mul c
  have hgd (X : ℝ) : HasDerivAt g (deriv g X) X := by
    rw [(hgd' X).deriv]
    exact hgd' X
  have hgdd (X : ℝ) : HasDerivAt (deriv g) ((s^2+(V X:ℂ))*g X) X := by
    rw [show deriv g = fun t => c*deriv U.value t from funext (fun t => (hgd' t).deriv)]
    convert (U.hasDeriv_first X).const_mul c using 1
    dsimp [g]
    ring
  have h0 : H.value X0 = g X0 := by dsimp [g,c]; field_simp
  have h1 : deriv H.value X0 = deriv g X0 := by
    rw [(hgd' X0).deriv]
    have hw := wronskianAt_eq_denominator H U X0
    rw [hW] at hw
    dsimp [wronskianAt,RWZ.wronskian] at hw
    dsimp [c]
    field_simp
    linear_combination -hw
  have he : H.value = g := complex_scalar_ode_initial_unique (by fun_prop)
    H.hasDeriv_value H.hasDeriv_first hgd hgdd X0 h0 h1
  have hpt : deriv H.value = fun X => c*deriv U.value X := by
    rw [he]
    exact funext (fun X => (hgd' X).deriv)
  have hHt : Tendsto H.value atTop (𝓝 0) := by
    rw [he]
    simpa only [mul_zero] using hUtop.const_mul c
  have hHpt : Tendsto (deriv H.value) atTop (𝓝 0) := by
    rw [hpt]
    simpa only [mul_zero] using hUptop.const_mul c
  have hz := positive_decaying_ode_zero hs hpos H.hasDeriv_value H.hasDeriv_first
    hHbot hHt hHpbot hHpt
  obtain ⟨X,hX⟩ := hH
  exact hX (congrFun hz X)

end RWZ.GreenKernel.Volt

#print axioms RWZ.GreenKernel.Volt.positive_decaying_ode_zero
#print axioms RWZ.GreenKernel.Volt.positive_denominator_ne_zero
