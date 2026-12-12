import RWZ.RightDirectContourCells
import RWZ.SpectralContourCompletionUpperBoundary
import RWZ.ReflectedLowerContoursIdentity

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ExteriorJost ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- Canonical FULL upper trace minus the SAME actual RIGHT direct field.
Its equality to the existing coefficient-defined G+ is proved below. -/
noncomputable def upperReflected (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y : ℝ) (k : ℂ) : ℂ :=
  upperIntegrand p ell hell T X Y k-RightJost.directFrequencyIntegrand p ell σ T X Y k

theorem actual_upper_bank_trace (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {k : ℂ}
    (hi : 0≤k.im) (hk : k≠0) (hb : 0≤σ*k.re) :
    upperIntegrand p ell hell T X Y k=integrand p ell hell σ T X Y k := by
  by_cases hu : 0<k.im
  · rw [actual_upper_integrand_eq p ell hell T X Y hu]
    exact actual_integrand_upper_same p ell hell 1 σ T X Y hu
  · have hki : k.im=0 := le_antisymm (le_of_not_gt hu) hi
    have hkr : k.re≠0 := by intro he;exact hk (Complex.ext he hki)
    unfold upperIntegrand
    rcases hσ with rfl|rfl
    · rw [if_pos (by simpa using hb)]
    · have hle : k.re≤0 := by simpa using hb
      have hlt : k.re<0 := lt_of_le_of_ne hle hkr
      rw [if_neg (not_le.mpr hlt)]

theorem actual_upper_full_green (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {k : ℂ}
    (hi : 0≤k.im) (hk : k≠0) (hb : 0≤σ*k.re) :
    upperIntegrand p ell hell T X Y k=
      Complex.exp (-I*k*(T:ℂ))*ContinuedUP.green p ell hell σ (-I*k) X Y := by
  rw [actual_upper_bank_trace p ell hell hσ T X Y hi hk hb,integrand]
  congr 1
  have hD : (damping (-I*k) σ).re=σ*k.re := right_direct_arc_damping_re k σ
  by_cases hu : 0<k.im
  · have hs : 0<(-I*k).re := by simpa using hu
    rw [bank_kernel_upper p ell hell σ hs]
    exact (ContinuedUP.green_UHP_eq p ell hell hσ hs (by rw [hD];exact hb) X Y).symm
  · have hki : k.im=0 := le_antisymm (le_of_not_gt hu) hi
    have hkr : k.re≠0 := by intro he;exact hk (Complex.ext he hki)
    have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
    have hp : 0<σ*k.re := lt_of_le_of_ne hb (mul_ne_zero hσ0 hkr).symm
    exact bank_kernel_ordinary p ell hell hσ (by change 0<(damping (-I*k) σ).re;rw [hD];exact hp) X Y

/-- Actual G+ matching on the ENTIRE closed upper compatible bank,
including both nonzero real-frequency endpoints and the positive axis.
All W/nonzero/source safeguards are derived, not caller premises. -/
theorem actual_upper_reflected_coefficient (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hX : 0<X) (hY : 0<Y) (T : ℝ)
    {k : ℂ} (hi : 0≤k.im) (hk : k≠0) (hb : 0≤σ*k.re) :
    upperReflected p ell hell σ T X Y k=
      Complex.exp (-I*k*(T:ℂ))*RightJost.reflectedSplit p ell hell σ (-I*k) X Y := by
  have hs : -I*k≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk
  have hre : 0≤(-I*k).re := by simpa using hi
  have hd : 0≤(damping (-I*k) σ).re := by rw [right_direct_arc_damping_re];exact hb
  have hW := ContinuedUP.fullW_closed_nonzero p ell hell hσ hre hs hd
  have he := ReflectedLowerContours.right_eq_full_sub_direct p ell hell hσ hs hd hW hX hY
  unfold upperReflected
  rw [actual_upper_full_green p ell hell hσ T X Y hi hk hb]
  dsimp [RightJost.directFrequencyIntegrand]
  change Complex.exp (-I*k*(T:ℂ))*ContinuedUP.green p ell hell σ (-I*k) X Y-
    Complex.exp (-I*k*(T:ℂ))*RightJost.directSplit p ell σ (-I*k) X Y=
      Complex.exp (-I*k*(T:ℂ))*ReflectedLowerContours.rightKernel p ell hell σ (-I*k) X Y
  rw [he]
  dsimp only [rightDirectArcSplit]
  ring

end RWZ.SpectralContourRefinement.RightMixed
