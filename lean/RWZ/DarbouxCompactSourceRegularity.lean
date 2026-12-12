import RWZ.DarbouxGreen
import RWZ.PhysicalCompactInverseExterior
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Compact-source Darboux regularity with the physical potentials.
The forced first row cancels U' before it is differentiated. No U'' input. -/
namespace RWZ.DarbouxCompactSource
open Set Filter GreenKernel
open scoped Topology

noncomputable def frequencyFactor (L : ℝ) (s : ℂ) : ℂ :=
  (darbouxGamma L:ℂ)^2-s^2

noncomputable def transform (L : ℝ) (s : ℂ) (f g : ℝ → ℂ) (X : ℝ) : ℂ :=
  (darbouxWave (physicalDarbouxU L) g X+f X)/frequencyFactor L s

noncomputable def transformFirst (L : ℝ) (s : ℂ) (f g : ℝ → ℂ) (X : ℝ) : ℂ :=
  ((physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*g X+
    physicalDarbouxU L X*deriv g X+physicalDarbouxU L X*f X)/frequencyFactor L s

theorem super_continuous {L : ℝ} (hL : 6≤L) : Continuous (physicalDarbouxU L) :=
  (show Differentiable ℝ (physicalDarbouxU L) from
    fun X => (physical_darboux_complex_derivative hL X).differentiableAt).continuous

theorem adjoint_continuous {L : ℝ} (hL : 6≤L) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) : Continuous (darbouxAdjointWave (physicalDarbouxU L) f) := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact hd.continuous.neg.add ((super_continuous hL).mul hf.continuous)

theorem adjoint_compact (L : ℝ) {f : ℝ → ℂ} (hfc : HasCompactSupport f) :
    HasCompactSupport (darbouxAdjointWave (physicalDarbouxU L) f) := by
  have hn : HasCompactSupport (fun X => -deriv f X) :=
    hfc.deriv.comp_left (g := fun z : ℂ => -z) (by simp)
  exact hn.add hfc.mul_left

/-- Actual forced Dg first row, with cancellation of the U' term. -/
theorem forced_first {L : ℝ} (hL : 6≤L) (s : ℂ) (f g : ℝ → ℂ)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g)
      ((s^2+(physicalRW L X:ℂ))*g X+darbouxAdjointWave (physicalDarbouxU L) f X) X)
    (X : ℝ) :
    HasDerivAt (darbouxWave (physicalDarbouxU L) g)
      ((physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*g X+
        physicalDarbouxU L X*deriv g X+darbouxAdjointWave (physicalDarbouxU L) f X) X := by
  have hk : (Complex.I*s)^2 = -s^2 := by ring_nf; simp [Complex.I_sq]
  have hU (x : ℝ) := (physical_darboux_complex_derivative hL x).differentiableAt.hasDerivAt
  have hgd (x : ℝ) : HasDerivAt (deriv g)
      ((physicalDarbouxU L x^2-deriv (physicalDarbouxU L) x-
        (darbouxGamma L:ℂ)^2-(Complex.I*s)^2)*g x+
        darbouxAdjointWave (physicalDarbouxU L) f x) x := by
    rw [←(physical_darboux_complex_factorization hL x).1, hk]
    convert hgg x using 1
    ring
  have hh := darboux_forced_wave_derivative (physicalDarbouxU L) g
    (darbouxAdjointWave (physicalDarbouxU L) f) (darbouxGamma L) (Complex.I*s) hU hg hgd X
  simpa only [hk,sub_neg_eq_add] using hh

/-- The +f contact cancels the derivative of f in the first output row. -/
theorem transform_hasDeriv {L : ℝ} (hL : 6≤L) (s : ℂ) (f g : ℝ → ℂ)
    (hf : Differentiable ℝ f)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g)
      ((s^2+(physicalRW L X:ℂ))*g X+darbouxAdjointWave (physicalDarbouxU L) f X) X)
    (X : ℝ) : HasDerivAt (transform L s f g) (transformFirst L s f g X) X := by
  have h := (((forced_first hL s f g hg hgg X).add (hf X).hasDerivAt).div_const
    (frequencyFactor L s))
  convert h using 1
  dsimp [transformFirst,darbouxAdjointWave]
  ring

/-- Differentiability of the explicit first row needs U,U',g,g',g'' and f'. -/
theorem transformFirst_differentiable {L : ℝ} (hL : 6≤L) (s : ℂ) (f g : ℝ → ℂ)
    (hf : Differentiable ℝ f)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g)
      ((s^2+(physicalRW L X:ℂ))*g X+darbouxAdjointWave (physicalDarbouxU L) f X) X) :
    Differentiable ℝ (transformFirst L s f g) := by
  intro X
  have hu := (physical_darboux_complex_derivative hL X).differentiableAt
  have ha := ((hu.pow 2).sub_const ((darbouxGamma L:ℂ)^2)).add_const (s^2)
  exact (((ha.mul (hg X).differentiableAt).add
    (hu.mul (hgg X).differentiableAt)).add (hu.mul (hf X))).div_const _

/-- Frozen local Darboux source identity, now with actual s=-ik convention. -/
theorem transform_source {L : ℝ} (hL : 6≤L) (s : ℂ) (f g : ℝ → ℂ)
    (hC : frequencyFactor L s≠0) (hf : ContDiff ℝ 2 f)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g)
      ((s^2+(physicalRW L X:ℂ))*g X+darbouxAdjointWave (physicalDarbouxU L) f X) X)
    (X : ℝ) :
    deriv (deriv (transform L s f g)) X =
      (s^2+(physicalZerilli ((L-2)/2) X:ℂ))*transform L s f g X+f X := by
  have hk : (Complex.I*s)^2 = -s^2 := by ring_nf; simp [Complex.I_sq]
  have hc : (darbouxGamma L:ℂ)^2+(Complex.I*s)^2≠0 := by
    simpa only [hk,←sub_eq_add_neg] using hC
  have hfd : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x => (hf.differentiable (by norm_num) x).hasDerivAt
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hfdd : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    fun x => (hd.differentiable (by norm_num) x).hasDerivAt
  have hgd (x : ℝ) : HasDerivAt (deriv g)
      (((physicalRW L x:ℂ)-(Complex.I*s)^2)*g x+
        darbouxAdjointWave (physicalDarbouxU L) f x) x := by
    rw [hk]
    convert hgg x using 1
    ring
  have he := physical_darboux_green_source_equation hL (Complex.I*s) f g hc
    hfd hfdd hg hgd X
  have hh : deriv (deriv (transform L s f g)) X+
      (-s^2-(physicalZerilli ((L-2)/2) X:ℂ))*transform L s f g X=f X := by
    simpa only [hk,←sub_eq_add_neg,transform,frequencyFactor] using he
  linear_combination hh

/-- Second derivative of the ACTUAL transformed source solution. -/
theorem transform_hasDeriv_first {L : ℝ} (hL : 6≤L) (s : ℂ) (f g : ℝ → ℂ)
    (hC : frequencyFactor L s≠0) (hf : ContDiff ℝ 2 f)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g)
      ((s^2+(physicalRW L X:ℂ))*g X+darbouxAdjointWave (physicalDarbouxU L) f X) X)
    (X : ℝ) :
    HasDerivAt (deriv (transform L s f g))
      ((s^2+(physicalZerilli ((L-2)/2) X:ℂ))*transform L s f g X+f X) X := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have he : deriv (transform L s f g)=transformFirst L s f g :=
    funext (fun x => (transform_hasDeriv hL s f g hfd hg hgg x).deriv)
  have hd : Differentiable ℝ (deriv (transform L s f g)) := by
    rw [he]
    exact transformFirst_differentiable hL s f g hfd hg hgg
  simpa only [transform_source hL s f g hC hf hg hgg X] using (hd X).hasDerivAt

/-- C² is proved for the output, rather than supplied to the inverse identification. -/
theorem transform_regularity {L : ℝ} (hL : 6≤L) (s : ℂ) (f g : ℝ → ℂ)
    (hC : frequencyFactor L s≠0) (hf : ContDiff ℝ 2 f)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g)
      ((s^2+(physicalRW L X:ℂ))*g X+darbouxAdjointWave (physicalDarbouxU L) f X) X) :
    ContDiff ℝ 2 (transform L s f g) := by
  have hd : Differentiable ℝ (transform L s f g) :=
    fun X => (transform_hasDeriv hL s f g (hf.differentiable (by norm_num)) hg hgg X).differentiableAt
  have hd1 : Differentiable ℝ (deriv (transform L s f g)) :=
    fun X => (transform_hasDeriv_first hL s f g hC hf hg hgg X).differentiableAt
  have hc2 : Continuous (deriv (deriv (transform L s f g))) := by
    rw [funext (transform_source hL s f g hC hf hg hgg)]
    have hz : Continuous (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)) := by
      have := physical_zerilli_continuous (by linarith : 2≤(L-2)/2)
      fun_prop
    exact (hz.mul hd.continuous).add hf.continuous
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num]
  exact contDiff_succ_iff_deriv.mpr ⟨hd,by simp,contDiff_one_iff_deriv.mpr ⟨hd1,hc2⟩⟩

end RWZ.DarbouxCompactSource
