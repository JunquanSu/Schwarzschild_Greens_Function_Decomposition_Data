import RWZ.GreenKernelVolterraPhysical

/-! Conserved imaginary current on the nonzero real-frequency boundary.
The SAME actual Volterra IN and reflected UP are used throughout.
No positive-potential, small-mass, prescribed-current or W conclusion is
an input. The equation is f''=(s^2+V)f and Re(s)=0.
-/
namespace RWZ.GreenKernel.RealBoundary
open Set Filter MeasureTheory
open scoped Topology

noncomputable def current (f fp : ℝ → ℂ) (X : ℝ) : ℝ :=
  (starRingEnd ℂ (f X)*fp X).im

theorem current_algebra {s : ℂ} (hs : s.re = 0) (f fp : ℂ) (v : ℝ) :
    (starRingEnd ℂ fp*fp+starRingEnd ℂ f*((s^2+(v:ℂ))*f)).im = 0 := by
  simp [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    pow_two,hs]
  ring

theorem current_hasDeriv {s : ℂ} (hs : s.re = 0) {V : ℝ → ℝ}
    {f fp : ℝ → ℂ} (hfd : ∀ X, HasDerivAt f (fp X) X)
    (hfpd : ∀ X, HasDerivAt fp ((s^2+(V X:ℂ))*f X) X) (X : ℝ) :
    HasDerivAt (current f fp) 0 X := by
  have hc : HasDerivAt (fun t => starRingEnd ℂ (f t)) (starRingEnd ℂ (fp X)) X :=
    (Complex.conjCLE:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt X (hfd X)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt X (hc.mul (hfpd X))
  convert hi using 1
  exact (current_algebra hs (f X) (fp X) (V X)).symm

theorem current_constant {s : ℂ} (hs : s.re = 0) {V : ℝ → ℝ}
    {f fp : ℝ → ℂ} (hfd : ∀ X, HasDerivAt f (fp X) X)
    (hfpd : ∀ X, HasDerivAt fp ((s^2+(V X:ℂ))*f X) X) (X Y : ℝ) :
    current f fp X = current f fp Y :=
  is_const_of_deriv_eq_zero (fun Z => (current_hasDeriv hs hfd hfpd Z).differentiableAt)
    (fun Z => (current_hasDeriv hs hfd hfpd Z).deriv) X Y

/-- The oscillatory phase has modulus one; no limit of the phase is used. -/
theorem phase_conj_mul {s : ℂ} (hs : s.re = 0) (X : ℝ) :
    starRingEnd ℂ (Complex.exp (s*(X:ℂ)))*Complex.exp (s*(X:ℂ)) = 1 := by
  rw [←Complex.exp_conj,←Complex.exp_add]
  have he : starRingEnd ℂ (s*(X:ℂ))+s*(X:ℂ) = 0 := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hs]
  rw [he,Complex.exp_zero]

theorem phase_norm {s : ℂ} (hs : s.re = 0) (X : ℝ) :
    ‖Complex.exp (s*(X:ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,hs]

theorem in_current_formula {s : ℂ} (hs : s.re = 0) {V : ℝ → ℝ}
    (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    current (complexHorizonIN V s) (deriv (complexHorizonIN V s)) X =
      (starRingEnd ℂ (complexHorizonEnvelope V s X)*
        (s*complexHorizonEnvelope V s X+complexHorizonFlux V s X)).im := by
  unfold current
  rw [(Volt.in_derivative hs.ge hs0 hV hVc X).deriv]
  unfold complexHorizonIN complexHorizonINprime
  rw [map_mul]
  have he := phase_conj_mul hs X
  congr 1
  calc
    _ = (starRingEnd ℂ (Complex.exp (s*(X:ℂ)))*Complex.exp (s*(X:ℂ)))*
        (starRingEnd ℂ (complexHorizonEnvelope V s X)*
          (s*complexHorizonEnvelope V s X+complexHorizonFlux V s X)) := by ring
    _ = _ := by rw [he,one_mul]

theorem in_current_limit {s : ℂ} (hs : s.re = 0) {V : ℝ → ℝ}
    (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (current (complexHorizonIN V s) (deriv (complexHorizonIN V s)))
      atBot (𝓝 s.im) := by
  have hu := Volt.envelope_atBot hs.ge hs0 hV hVc
  have hp := Volt.flux_atBot hs.ge hs0 hV hVc
  have hc := (Complex.continuous_conj.tendsto 1).comp hu
  have ht := hc.mul ((hu.const_mul s).add hp)
  simp only [map_one,mul_one,add_zero,one_mul] at ht
  have hi := (Complex.continuous_im.tendsto s).comp ht
  exact hi.congr' (Eventually.of_forall (fun X => (in_current_formula hs hs0 hV hVc X).symm))

theorem in_current {s : ℂ} (hs : s.re = 0) {V : ℝ → ℝ}
    (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    current (complexHorizonIN V s) (deriv (complexHorizonIN V s)) X = s.im := by
  have hc (Y : ℝ) : current (complexHorizonIN V s) (deriv (complexHorizonIN V s)) Y =
      current (complexHorizonIN V s) (deriv (complexHorizonIN V s)) X :=
    current_constant hs (Volt.inClassical hs.ge hs0 hV hVc).hasDeriv_value
      (Volt.inClassical hs.ge hs0 hV hVc).hasDeriv_first Y X
  have ht : Tendsto (current (complexHorizonIN V s) (deriv (complexHorizonIN V s))) atBot
      (𝓝 (current (complexHorizonIN V s) (deriv (complexHorizonIN V s)) X)) := by
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hc Y).symm))
  exact tendsto_nhds_unique ht (in_current_limit hs hs0 hV hVc)

theorem up_derivative {V : ℝ → ℝ} {s : ℂ} (hs : 0 ≤ s.re)
    (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    deriv (Volt.upClassical hs hs0 hV hVc).value X =
      -deriv (complexHorizonIN (reflectedPotential V) s) (-X) := by
  have hd := (Volt.inClassical hs hs0 (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg)).hasDeriv_value (-X)
  have he := hd.scomp X (hasDerivAt_id X).neg
  simpa using he.deriv

theorem up_unit_boundary {V : ℝ → ℝ} {s : ℂ} (hs : 0 ≤ s.re)
    (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (fun X => (Volt.upClassical hs hs0 hV hVc).value X/
      Complex.exp ((-s)*(X:ℂ))) atTop (𝓝 1) := by
  have ht := (Volt.in_unit_boundary hs hs0 (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg)).comp tendsto_neg_atTop_atBot
  apply ht.congr'
  filter_upwards [] with X
  change complexHorizonIN (reflectedPotential V) s (-X)/Complex.exp (s*((-X:ℝ):ℂ)) = _
  congr 2
  push_cast
  ring

theorem up_derivative_unit_boundary {V : ℝ → ℝ} {s : ℂ} (hs : 0 ≤ s.re)
    (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (fun X => deriv (Volt.upClassical hs hs0 hV hVc).value X/
      ((-s)*Complex.exp ((-s)*(X:ℂ)))) atTop (𝓝 1) := by
  have ht := (Volt.in_derivative_unit_boundary hs hs0 (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg)).comp tendsto_neg_atTop_atBot
  apply ht.congr'
  filter_upwards [] with X
  rw [up_derivative]
  have he : s*((-X:ℝ):ℂ) = (-s)*(X:ℂ) := by push_cast; ring
  change deriv (complexHorizonIN (reflectedPotential V) s) (-X)/
    (s*Complex.exp (s*((-X:ℝ):ℂ))) = _
  rw [he]
  ring

theorem up_current {s : ℂ} (hs : s.re = 0) {V : ℝ → ℝ}
    (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    current (Volt.upClassical hs.ge hs0 hV hVc).value
      (deriv (Volt.upClassical hs.ge hs0 hV hVc).value) X = -s.im := by
  unfold current
  rw [up_derivative]
  change (starRingEnd ℂ (complexHorizonIN (reflectedPotential V) s (-X))*
    -deriv (complexHorizonIN (reflectedPotential V) s) (-X)).im = _
  rw [mul_neg,Complex.neg_im]
  exact congrArg Neg.neg (in_current hs hs0 (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg) (-X))

end RWZ.GreenKernel.RealBoundary

#print axioms RWZ.GreenKernel.RealBoundary.current_constant
#print axioms RWZ.GreenKernel.RealBoundary.in_current
#print axioms RWZ.GreenKernel.RealBoundary.up_current

/-
Retained saved-input Notebook expression. Replay the Input cell with
ToExpression; no unproved CAS output is a Lean premise.
REAL_BOUNDARY_NOTEBOOK_BEGIN
Notebook[{
Cell["Real nonzero-frequency conserved current and phase algebra", "Title"],
Cell["s=-ik=i beta; beta is real and nonzero. V is real, continuous and L1 with either sign. These exact algebra controls complement, and do not replace, the actual-state Lean proof. The ordered right basis is (UP(-s),UP(s)).", "Text"],
Cell[BoxData["ClearAll[q,p,a,b,v,beta,x,u,w,ff,fp,ss,fpp,jj,dj,ep,em,wr];\nchecks=Association[];\nck[n_,p_]:=(checks[n]=TrueQ[p]);\nff=q+I p; fp=a+I b; ss=I beta; fpp=(ss^2+v)ff;\njj=ComplexExpand[Im[Conjugate[ff]fp]];\ndj=Expand[a D[jj,q]+b D[jj,p]+ComplexExpand[Re[fpp]]D[jj,a]+ComplexExpand[Im[fpp]]D[jj,b]];\nck[\"conserved current for either sign of V\",dj===0];\nck[\"phase modulus one\",FullSimplify[Conjugate[Exp[I beta x]]Exp[I beta x],Assumptions->Element[{beta,x},Reals]]===1];\nck[\"IN current beta\",FullSimplify[ComplexExpand[Im[Conjugate[Exp[I beta x]]I beta Exp[I beta x]]]]===beta];\nck[\"UP current minus beta\",FullSimplify[ComplexExpand[Im[Conjugate[Exp[-I beta x]](-I beta)Exp[-I beta x]]]]===-beta];\nck[\"constant scalar current\",Expand[ComplexExpand[Im[Conjugate[(u+I w)ff](u+I w)fp]]-(u^2+w^2)jj]===0];\nck[\"global dependence contradiction\",Reduce[beta==-(u^2+w^2)beta&&beta!=0,{u,w,beta},Reals]===False];\nep=Exp[I beta x]; em=Exp[-I beta x];\nwr=Simplify[ep D[em,x]-em D[ep,x]];\nck[\"ordered right pair UP minus s then UP s\",wr===-2 I beta];\nck[\"reversed right pair\",Simplify[em D[ep,x]-ep D[em,x]]===2 I beta];\nck[\"free source jump plus one\",FullSimplify[wr/(-2 I beta),Assumptions->beta!=0]===1];\nck[\"wrong denominator sign rejected\",FullSimplify[wr/(2 I beta),Assumptions->beta!=0]===-1];\nck[\"wrong factor two current rejected\",(-3)!=2(-3)];\nck[\"negative beta retains sign\",(-3)!=Abs[-3]];\nchecks"], "Input"]
}]
REAL_BOUNDARY_NOTEBOOK_END
-/

