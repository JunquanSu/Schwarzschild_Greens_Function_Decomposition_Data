import RWZ.DarbouxCompactSourcePair
import RWZ.ActualBankDarbouxControls

/-! Actual whole continued-bank integral operator, including +Id/contact.
Only the natural nonpole fullW guard remains outside the physical UHP. -/
namespace RWZ.DarbouxCompactSource
open Set Filter GreenKernel PhysicalCompactInverse ExteriorJost
open scoped Topology

/-- Literal value dictionary for the frozen continued classical column. -/
theorem continued_classical_value (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) (s : ℂ) :
    (ContinuedUP.classical p ell hell σ s).value=ContinuedUP.value p ell σ s := rfl

/-- Both actual IN and UP spatial rows, with their distinct normalizers. -/
theorem bank_mode_rows (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s∈rayDampingDomain σ) :
    ModeRows (multipoleL ell) s ((darbouxGamma (multipoleL ell):ℂ)+s)
      (ContinuedUP.incoming .axial ell hell s) (ContinuedUP.incoming .polar ell hell s) ∧
    ModeRows (multipoleL ell) s ((darbouxGamma (multipoleL ell):ℂ)-s)
      (ContinuedUP.classical .axial ell hell σ s) (ContinuedUP.classical .polar ell hell σ s) := by
  constructor
  · exact ActualBankDarboux.incoming_rows ell hell hσ hd
  · intro X
    have h := ActualBankDarboux.up_rows ell hell hσ hd X
    simpa only [continued_classical_value,ContinuedUP.value_derivative .axial ell hell σ s,
      ContinuedUP.value_derivative .polar ell hell σ s] using h

/-- Actual transformed action: output C², explicit forced derivative, and
identification with the genuine polar whole-line integral. -/
theorem bank_transfer (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s∈rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let L := multipoleL ell
    let g := continuedAction .axial ell hell σ s (darbouxAdjointWave (physicalDarbouxU L) f)
    ContDiff ℝ 2 (transform L s f g) ∧
      (∀ X, HasDerivAt (deriv (transform L s f g))
        ((s^2+(physicalPotential .polar ell X:ℂ))*transform L s f g X+f X) X) ∧
      continuedAction .polar ell hell σ s f=transform L s f g := by
  have hz : ContinuedUP.fullW .polar ell hell σ s≠0 := by
    rwa [ActualBankDarboux.fullW_parity ell hell hσ hd]
  have hc : frequencyFactor (multipoleL ell) s≠0 :=
    ActualBankDarboux.frequency_factor_nonzero ell hd
  have hm := bank_mode_rows ell hell hσ hd
  exact pair_transfer (multipole_L_bound ell hell) s
    (ContinuedUP.incoming .axial ell hell s) (ContinuedUP.classical .axial ell hell σ s)
    (ContinuedUP.incoming .polar ell hell s) (ContinuedUP.classical .polar ell hell σ s)
    hW hz hc ((darbouxGamma (multipoleL ell):ℂ)+s)
    ((darbouxGamma (multipoleL ell):ℂ)-s) hm.1 hm.2 hf hfc

/-- FULL ordinary bank operator identity, not an off-source kernel statement.
No inverse, transformed-source equation or outgoing-class premise is supplied. -/
theorem bank_operator_identity (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s∈rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    continuedAction .polar ell hell σ s f = fun X =>
      (darbouxWave (physicalDarbouxU (multipoleL ell))
        (continuedAction .axial ell hell σ s
          (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) X+f X)/
        ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) :=
  (bank_transfer ell hell hσ hd hW hf hfc).2.2

/-- Both exact exterior value/derivative rows of the transformed source.
Amplitudes are explicit RW[Bf] moments times gamma±s divided by C. -/
theorem bank_exterior_rows (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s∈rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let L := multipoleL ell
    let H := ContinuedUP.incoming .axial ell hell s
    let U := ContinuedUP.classical .axial ell hell σ s
    let Bf := darbouxAdjointWave (physicalDarbouxU L) f
    let g := continuedAction .axial ell hell σ s Bf
    let cL := leftMoment H U Bf*((darbouxGamma L:ℂ)+s)/frequencyFactor L s
    let cR := rightMoment H U Bf*((darbouxGamma L:ℂ)-s)/frequencyFactor L s
    ∃ a b : ℝ, a<b ∧
      (∀ X, X<a → transform L s f g X=cL*(ContinuedUP.incoming .polar ell hell s).value X ∧
        deriv (transform L s f g) X=cL*deriv (ContinuedUP.incoming .polar ell hell s).value X) ∧
      (∀ X, b<X → transform L s f g X=cR*ContinuedUP.value .polar ell σ s X ∧
        deriv (transform L s f g) X=cR*ContinuedUP.first .polar ell σ s X) := by
  have hm := bank_mode_rows ell hell hσ hd
  have ht := transform_exterior_rows (multipole_L_bound ell hell) s
    (ContinuedUP.incoming .axial ell hell s) (ContinuedUP.classical .axial ell hell σ s)
    (ContinuedUP.incoming .polar ell hell s) (ContinuedUP.classical .polar ell hell σ s)
    hW ((darbouxGamma (multipoleL ell):ℂ)+s)
    ((darbouxGamma (multipoleL ell):ℂ)-s) hm.1 hm.2 hf hfc
  simpa only [continued_classical_value,ContinuedUP.value_derivative .polar ell hell σ s] using ht

/-- Both strict physical lower k banks inherit the whole +Id operator.
The nonpole guard concerns the actual continued RW full W. -/
theorem lower_bank_operator_identity (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {k : ℂ} (_hlower : k.im<0)
    (hside : 0<σ*k.re) (hW : ContinuedUP.fullW .axial ell hell σ (-Complex.I*k)≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    continuedAction .polar ell hell σ (-Complex.I*k) f = fun X =>
      (darbouxWave (physicalDarbouxU (multipoleL ell))
        (continuedAction .axial ell hell σ (-Complex.I*k)
          (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) X+f X)/
        ((darbouxGamma (multipoleL ell):ℂ)^2-(-Complex.I*k)^2) :=
  bank_operator_identity ell hell hσ (ActualBankDarboux.lower_bank_domain hside) hW hf hfc

end RWZ.DarbouxCompactSource
