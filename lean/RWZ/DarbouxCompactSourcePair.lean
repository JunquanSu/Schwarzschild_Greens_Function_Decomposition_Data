import RWZ.DarbouxCompactSourceOutgoing

/-! Whole operator composition from actual-compatible columns, proved through
compact support, the +source equation and exact exterior uniqueness. -/
namespace RWZ.DarbouxCompactSource
open Set Filter GreenKernel PhysicalCompactInverse
open scoped Topology

/-- Both physical spatial rows of a homogeneous Darboux map. -/
def ModeRows (L : ℝ) (s a : ℂ)
    (H : ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (Z : ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ))) : Prop :=
  ∀ X, a*Z.value X=deriv H.value X+physicalDarbouxU L X*H.value X ∧
    a*deriv Z.value X=(physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*H.value X+
      physicalDarbouxU L X*deriv H.value X

/-- The actual compact action of Bf supplies the forced g equation internally. -/
theorem pair_operator_identity {L : ℝ} (hL : 6≤L) (s : ℂ)
    (H U : ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (Z V : ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (hW : denominator H U≠0) (hZ : denominator Z V≠0)
    (hC : frequencyFactor L s≠0) (aH aU : ℂ)
    (hH : ModeRows L s aH H Z) (hU : ModeRows L s aU U V)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    action Z V f=transform L s f
      (action H U (darbouxAdjointWave (physicalDarbouxU L) f)) := by
  let Bf := darbouxAdjointWave (physicalDarbouxU L) f
  let g := action H U Bf
  have hbc : Continuous Bf := adjoint_continuous hL hf
  have hbf : HasCompactSupport Bf := adjoint_compact L hfc
  have hg (X : ℝ) : HasDerivAt g (deriv g X) X :=
    (differentiable H U hbc hbf X).hasDerivAt
  have hgg (X : ℝ) := hasDeriv_first H U hW hbc hbf X
  have hd (X : ℝ) : HasDerivAt (transform L s f g) (deriv (transform L s f g) X) X :=
    (transform_hasDeriv hL s f g (hf.differentiable (by norm_num)) hg hgg X).differentiableAt.hasDerivAt
  have hdd := transform_hasDeriv_first hL s f g hC hf hg hgg
  obtain ⟨a,b,_,hl,hr⟩ := transform_exterior_rows hL s H U Z V hW aH aU hH hU hf hfc
  let cL := leftMoment H U Bf*aH/frequencyFactor L s
  let cR := rightMoment H U Bf*aU/frequencyFactor L s
  have hLeft : transform L s f g=ᶠ[atBot] fun X => cL*Z.value X := by
    filter_upwards [eventually_lt_atBot a] with X hX
    exact (hl X hX).1
  have hRight : transform L s f g=ᶠ[atTop] fun X => cR*V.value X := by
    filter_upwards [eventually_gt_atTop b] with X hX
    exact (hr X hX).1
  have hA : Continuous (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)) := by
    have := physical_zerilli_continuous (by linarith : 2≤(L-2)/2)
    fun_prop
  exact (outgoing_source_unique hA Z V hZ hf.continuous hfc
    (transform L s f g) hd hdd cL cR hLeft hRight).symm

/-- C² and the actual forced second row are derived before identifying the
polar integral; no regularity or inverse premise for the output is assumed. -/
theorem pair_transfer {L : ℝ} (hL : 6≤L) (s : ℂ)
    (H U : ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (Z V : ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (hW : denominator H U≠0) (hZ : denominator Z V≠0)
    (hC : frequencyFactor L s≠0) (aH aU : ℂ)
    (hH : ModeRows L s aH H Z) (hU : ModeRows L s aU U V)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let g := action H U (darbouxAdjointWave (physicalDarbouxU L) f)
    ContDiff ℝ 2 (transform L s f g) ∧
      (∀ X, HasDerivAt (deriv (transform L s f g))
        ((s^2+(physicalZerilli ((L-2)/2) X:ℂ))*transform L s f g X+f X) X) ∧
      action Z V f=transform L s f g := by
  dsimp only
  let Bf := darbouxAdjointWave (physicalDarbouxU L) f
  let g := action H U Bf
  have hbc : Continuous Bf := adjoint_continuous hL hf
  have hbf : HasCompactSupport Bf := adjoint_compact L hfc
  have hg (X : ℝ) : HasDerivAt g (deriv g X) X :=
    (differentiable H U hbc hbf X).hasDerivAt
  have hgg (X : ℝ) := hasDeriv_first H U hW hbc hbf X
  exact ⟨transform_regularity hL s f g hC hf hg hgg,
    transform_hasDeriv_first hL s f g hC hf hg hgg,
    pair_operator_identity hL s H U Z V hW hZ hC aH aU hH hU hf hfc⟩

end RWZ.DarbouxCompactSource
