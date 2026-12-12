import RWZ.DarbouxCompactSourceRegularity
import RWZ.DarbouxKernel

/-! Exact compact-source exterior rows and conserved-W uniqueness.
The outgoing class is exact IN/UP multiples outside compact intervals;
no decay or growing-direction uniqueness is assumed. -/
namespace RWZ.DarbouxCompactSource
open Set Filter MeasureTheory GreenKernel PhysicalCompactInverse
open scoped Topology

noncomputable def leftMoment {A : ℝ → ℂ} (H U : ClassicalSolution A) (f : ℝ → ℂ) : ℂ :=
  (∫ t, U.value t*f t)/denominator H U
noncomputable def rightMoment {A : ℝ → ℂ} (H U : ClassicalSolution A) (f : ℝ → ℂ) : ℂ :=
  (∫ t, H.value t*f t)/denominator H U

/-- Compact support gives exact exterior value AND derivative rows. -/
theorem action_exterior_rows {A : ℝ → ℂ} (H U : ClassicalSolution A)
    (f : ℝ → ℂ) (hfc : HasCompactSupport f) :
    ∃ a b : ℝ, a<b ∧ Function.support f⊆Ioc a b ∧
      (∀ X, X<a → action H U f X=leftMoment H U f*H.value X ∧
        deriv (action H U f) X=leftMoment H U f*deriv H.value X) ∧
      (∀ X, b<X → action H U f X=rightMoment H U f*U.value X ∧
        deriv (action H U f) X=rightMoment H U f*deriv U.value X) := by
  obtain ⟨a,b,ha,hb,hsupp⟩ := exists_cutoff hfc 0
  have hl : Function.support f⊆Ici a := fun _ h => (hsupp h).1.le
  have hr : Function.support f⊆Iic b := fun _ h => (hsupp h).2
  refine ⟨a,b,ha.trans hb,hsupp,?_,?_⟩
  · intro X hX
    constructor
    · rw [exterior_left H U f hl hX.le]
      dsimp [leftMoment]; ring
    · rw [(exterior_left_hasDeriv H U f hl hX).deriv]
      dsimp [leftMoment]; ring
  · intro X hX
    constructor
    · rw [exterior_right H U f hr hX.le]
      dsimp [rightMoment]; ring
    · rw [(exterior_right_hasDeriv H U f hr hX).deriv]
      dsimp [rightMoment]; ring

/-- A generic compact source inverse is unique in the explicit outgoing class.
The source equation of the integral is the frozen proved +1 theorem. -/
theorem outgoing_source_unique {A : ℝ → ℂ} (hA : Continuous A)
    (H U : ClassicalSolution A) (hW : denominator H U≠0)
    {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (g : ℝ → ℂ) (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g) (A X*g X+f X) X)
    (cL cR : ℂ)
    (hL : g=ᶠ[atBot] fun X => cL*H.value X)
    (hR : g=ᶠ[atTop] fun X => cR*U.value X) : g=action H U f := by
  let d : ℝ → ℂ := fun X => g X-action H U f X
  have hd (X : ℝ) : HasDerivAt d (deriv g X-deriv (action H U f) X) X :=
    (hg X).sub ((differentiable H U hf hfc X).hasDerivAt)
  have he : deriv d=fun X => deriv g X-deriv (action H U f) X :=
    funext (fun X => (hd X).deriv)
  have hdd (X : ℝ) : HasDerivAt (deriv d) (A X*d X) X := by
    rw [he]
    convert (hgg X).sub (hasDeriv_first H U hW hf hfc X) using 1
    dsimp [d]; ring
  let G : ClassicalSolution A := classicalOfState hA d
    (fun X => by rw [he]; exact hd X) hdd
  obtain ⟨a,b,_,_,hl,hr⟩ := action_exterior_rows H U f hfc
  have hl' : G.value=ᶠ[atBot] fun X => (cL-leftMoment H U f)*H.value X := by
    filter_upwards [hL,eventually_lt_atBot a] with X hgX hX
    change g X-action H U f X=_
    rw [hgX,(hl X hX).1]; ring
  have hr' : G.value=ᶠ[atTop] fun X => (cR-rightMoment H U f)*U.value X := by
    filter_upwards [hR,eventually_gt_atTop b] with X hgX hX
    change g X-action H U f X=_
    rw [hgX,(hr X hX).1]; ring
  have hz := outgoing_homogeneous_unique hA H U G hW
    (cL-leftMoment H U f) (cR-rightMoment H U f) hl' hr'
  funext X
  exact sub_eq_zero.mp (congrFun hz X)

/-- The normalized mode identity supplies both Darboux rows, via the actual ODE. -/
theorem rows_of_normalized {L : ℝ} (hL : 6≤L) (s a : ℂ) (ha : a≠0)
    (H : ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (Z : ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (he : (fun X => darbouxWave (physicalDarbouxU L) H.value X/a)=Z.value) (X : ℝ) :
    a*Z.value X=deriv H.value X+physicalDarbouxU L X*H.value X ∧
    a*deriv Z.value X=(physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*H.value X+
      physicalDarbouxU L X*deriv H.value X := by
  have hv := (div_eq_iff ha).mp (congrFun he X)
  have hp := congrArg (fun f : ℝ → ℂ => deriv f X) he
  dsimp only at hp
  rw [((physical_darboux_classical_first hL s H X).div_const a).deriv] at hp
  have hp' := (div_eq_iff ha).mp hp
  have hk : (Complex.I*s)^2 = -s^2 := by ring_nf; simp [Complex.I_sq]
  rw [hk,sub_neg_eq_add] at hp'
  exact ⟨(mul_comm _ _).trans hv.symm,(mul_comm _ _).trans hp'.symm⟩

/-- The transformed actual source is exactly a polar IN/UP multiple in each
exterior, with explicit moment amplitudes and BOTH spatial rows. -/
theorem transform_exterior_rows {L : ℝ} (hL : 6≤L) (s : ℂ)
    (H U : ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (Z V : ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (hW : denominator H U≠0) (aH aU : ℂ)
    (hH : ∀ X, aH*Z.value X=deriv H.value X+physicalDarbouxU L X*H.value X ∧
      aH*deriv Z.value X=(physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*H.value X+
        physicalDarbouxU L X*deriv H.value X)
    (hU : ∀ X, aU*V.value X=deriv U.value X+physicalDarbouxU L X*U.value X ∧
      aU*deriv V.value X=(physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*U.value X+
        physicalDarbouxU L X*deriv U.value X)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let Bf := darbouxAdjointWave (physicalDarbouxU L) f
    let g := action H U Bf
    let cL := leftMoment H U Bf*aH/frequencyFactor L s
    let cR := rightMoment H U Bf*aU/frequencyFactor L s
    ∃ a b : ℝ, a<b ∧
      (∀ X, X<a → transform L s f g X=cL*Z.value X ∧
        deriv (transform L s f g) X=cL*deriv Z.value X) ∧
      (∀ X, b<X → transform L s f g X=cR*V.value X ∧
        deriv (transform L s f g) X=cR*deriv V.value X) := by
  dsimp only
  let Bf := darbouxAdjointWave (physicalDarbouxU L) f
  let g := action H U Bf
  have hbc : Continuous Bf := adjoint_continuous hL hf
  have hbf : HasCompactSupport Bf := adjoint_compact L hfc
  have hg (X : ℝ) : HasDerivAt g (deriv g X) X :=
    (differentiable H U hbc hbf X).hasDerivAt
  have hgg (X : ℝ) := hasDeriv_first H U hW hbc hbf X
  obtain ⟨af,bf,haf,hbf0,hsupp⟩ := exists_cutoff hfc 0
  obtain ⟨ag,bg,_,_,hl,hr⟩ := action_exterior_rows H U Bf hbf
  let a := min af ag
  let b := max bf bg
  have ha : a<0 := (min_le_left _ _).trans_lt haf
  have hb : 0<b := hbf0.trans_le (le_max_left _ _)
  refine ⟨a,b,ha.trans hb,?_,?_⟩
  · intro X hX
    have hxf : X<af := hX.trans_le (min_le_left _ _)
    have hxg : X<ag := hX.trans_le (min_le_right _ _)
    have hf0 : f X=0 := by
      apply Classical.byContradiction
      intro hn
      have ht := (hsupp hn).1
      linarith
    have gv := (hl X hxg).1
    have gp := (hl X hxg).2
    constructor
    · dsimp [transform,darbouxWave,g]
      rw [gv,gp,hf0]
      calc
        _=leftMoment H U Bf*(deriv H.value X+physicalDarbouxU L X*H.value X)/frequencyFactor L s := by ring
        _=_ := by rw [←(hH X).1]; ring
    · rw [(transform_hasDeriv hL s f g (hf.differentiable (by norm_num)) hg hgg X).deriv]
      dsimp [transformFirst,g]
      rw [gv,gp,hf0]
      calc
        _=leftMoment H U Bf*((physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*H.value X+
          physicalDarbouxU L X*deriv H.value X)/frequencyFactor L s := by ring
        _=_ := by rw [←(hH X).2]; ring
  · intro X hX
    have hxf : bf<X := (le_max_left _ _).trans_lt hX
    have hxg : bg<X := (le_max_right _ _).trans_lt hX
    have hf0 : f X=0 := by
      apply Classical.byContradiction
      intro hn
      have ht := (hsupp hn).2
      linarith
    have gv := (hr X hxg).1
    have gp := (hr X hxg).2
    constructor
    · dsimp [transform,darbouxWave,g]
      rw [gv,gp,hf0]
      calc
        _=rightMoment H U Bf*(deriv U.value X+physicalDarbouxU L X*U.value X)/frequencyFactor L s := by ring
        _=_ := by rw [←(hU X).1]; ring
    · rw [(transform_hasDeriv hL s f g (hf.differentiable (by norm_num)) hg hgg X).deriv]
      dsimp [transformFirst,g]
      rw [gv,gp,hf0]
      calc
        _=rightMoment H U Bf*((physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2+s^2)*U.value X+
          physicalDarbouxU L X*deriv U.value X)/frequencyFactor L s := by ring
        _=_ := by rw [←(hU X).2]; ring

end RWZ.DarbouxCompactSource
