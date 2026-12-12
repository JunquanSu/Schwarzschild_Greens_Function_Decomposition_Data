import RWZ.GreenKernelVolterraHolomorphic

/-! Relative parameter continuity of the SAME ordered Volterra series.
ExteriorJostClosed provides the read-only proof pattern. Here every term
is the existing real-potential complexHorizonTerm; nothing is replaced.
-/
namespace RWZ.GreenKernel.ClosedContinuation
open Set Filter MeasureTheory Metric
open scoped Topology

def closedDomain : Set ℂ := {s | 0 ≤ s.re ∧ s ≠ 0}

theorem kernel_parameter_continuous {s : ℂ} (hs : s ≠ 0) (X u : ℝ) :
    ContinuousAt (fun v => complexHorizonKernel v X u) s := by
  unfold complexHorizonKernel
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact mul_ne_zero (by norm_num) hs

theorem term_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) :
    ∀ n X, ContinuousOn (fun s => complexHorizonTerm V s n X) closedDomain := by
  intro n
  induction n with
  | zero => intro X; exact continuousOn_const
  | succ n ih =>
    intro X s hs
    let d := ‖s‖/2
    have hd : 0 < d := by dsimp [d]; exact half_pos (norm_pos_iff.mpr hs.2)
    have hds : d < ‖s‖ := by dsimp [d]; linarith [norm_pos_iff.mpr hs.2]
    have hnorm : ∀ᶠ v in 𝓝[closedDomain] s, d ≤ ‖v‖ :=
      (((continuous_norm.tendsto s).eventually (eventually_gt_nhds hds)).mono (fun _ h => h.le)).filter_mono
        nhdsWithin_le_nhds
    let F : ℂ → ℝ → ℂ := fun v u =>
      complexHorizonKernel v X u*(V u:ℂ)*complexHorizonTerm V v n u
    let A := ((potentialMass V/d)^n/(n.factorial:ℝ))/d
    have hm : ∀ᶠ v in 𝓝[closedDomain] s, AEStronglyMeasurable (F v) := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (((complex_horizon_kernel_continuous_right v X).aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp hV).aestronglyMeasurable).mul
        (complex_horizon_term_control hv.1 hv.2 hV n).1.aestronglyMeasurable)
    have hb : ∀ᶠ v in 𝓝[closedDomain] s, ∀ᵐ u, ‖F v u‖ ≤ A*|V u| := by
      filter_upwards [hnorm,self_mem_nhdsWithin] with v hvn hv
      apply Eventually.of_forall
      intro u
      have hk : ‖complexHorizonKernel v X u‖ ≤ 1/d :=
        (complex_horizon_kernel_bound hv.1 hv.2 X u).trans (one_div_le_one_div_of_le hd hvn)
      dsimp [F]
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ ((1/d)*|V u|)*((potentialMass V/d)^n/(n.factorial:ℝ)) := mul_le_mul
          (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
          (Volt.Hol.term_compact_bound hV hVc hv.1 hv.2 hd hvn n u)
          (norm_nonneg _) (by positivity)
        _ = _ := by dsimp [A]; ring
    apply continuousWithinAt_of_dominated hm hb (hV.abs.const_mul A)
    exact Eventually.of_forall (fun u =>
      (((kernel_parameter_continuous hs.2 X u).continuousWithinAt.mul continuousWithinAt_const).mul
        (ih u s hs)))

theorem envelope_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s => complexHorizonEnvelope V s X) closedDomain := by
  intro s hs
  let d := ‖s‖/2
  have hd : 0 < d := by dsimp [d]; exact half_pos (norm_pos_iff.mpr hs.2)
  have hds : d < ‖s‖ := by dsimp [d]; linarith [norm_pos_iff.mpr hs.2]
  let U := closedDomain ∩ {v : ℂ | d ≤ ‖v‖}
  have hsU : s ∈ U := ⟨hs,hds.le⟩
  have hUmem : U ∈ 𝓝[closedDomain] s := by
    apply Filter.inter_mem self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds
      (((continuous_norm.tendsto s).eventually (eventually_gt_nhds hds)).mono (fun _ h => h.le))
  have hf (n : ℕ) : ContinuousOn (fun v => complexHorizonTerm V v n X) U :=
    (term_closed_continuous hV hVc n X).mono inter_subset_left
  have hb (n : ℕ) (v : ℂ) (hv : v ∈ U) :
      ‖complexHorizonTerm V v n X‖ ≤ (potentialMass V/d)^n/(n.factorial:ℝ) :=
    Volt.Hol.term_compact_bound hV hVc hv.1.1 hv.1.2 hd hv.2 n X
  have hsum := continuousOn_tsum hf (Real.summable_pow_div_factorial (potentialMass V/d)) hb
  exact (hsum s hsU).mono_of_mem_nhdsWithin hUmem

theorem in_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s => complexHorizonIN V s X) closedDomain :=
  (by fun_prop : ContinuousOn (fun s : ℂ => Complex.exp (s*(X:ℂ))) _).mul
    (envelope_closed_continuous hV hVc X)

end RWZ.GreenKernel.ClosedContinuation

#print axioms RWZ.GreenKernel.ClosedContinuation.term_closed_continuous
#print axioms RWZ.GreenKernel.ClosedContinuation.envelope_closed_continuous
#print axioms RWZ.GreenKernel.ClosedContinuation.in_closed_continuous

/-
Retained executable Notebook expression; CAS output is not a Lean premise.
CLOSED_CONTINUATION_NOTEBOOK_BEGIN
Notebook[{
Cell["Closed half-plane continuation of the actual Volterra state", "Title"],
Cell["Saved-input exact controls only. The actual ordered-series/dominated-integral and canonical-state proofs are Lean declarations. s=eps+i beta approaches from eps>0; beta is real and nonzero. Fixed x<=y is the ordered free-kernel expression. No operator limiting-absorption or inverse-Fourier conclusion is encoded.", "Text"],
Cell[BoxData["ClearAll[beta,eps,x,y,t,q,d,m,sigma,n];\nchecks=Association[];\nck[name_,prop_]:=(checks[name]=TrueQ[prop]);\nass=Element[{beta,eps,x,y,t,q,d,sigma},Reals]&&beta!=0&&eps>=0&&t>=0&&q>=0&&d>0;\nck[\"closed damping\",FullSimplify[Abs[Exp[-2(eps+I beta)t]]<=1,Assumptions->ass]];\nck[\"nonzero-frequency lower bound\",FullSimplify[Abs[eps+I beta]>=Abs[beta],Assumptions->ass]];\nck[\"factorial total\",FullSimplify[Sum[(q/d)^n/n!,{n,0,Infinity}],Assumptions->ass]===Exp[q/d]];\nck[\"positive interior sequence\",FullSimplify[1/(n+1)>0,Assumptions->Element[n,Integers]&&n>=0]];\nck[\"interior sequence limit\",Limit[1/(n+1),n->Infinity]===0];\nck[\"automatic coefficient clearance\",FullSimplify[m+2 sigma>0,Assumptions->Element[{m,sigma},Reals]&&m>=1&&sigma>-1/4]];\nck[\"free IN parameter limit\",FullSimplify[Limit[Exp[(eps+I beta)x],eps->0,Direction->\"FromAbove\"],Assumptions->ass]===Exp[I beta x]];\nck[\"free derivative parameter limit\",FullSimplify[Limit[(eps+I beta)Exp[(eps+I beta)x],eps->0,Direction->\"FromAbove\"],Assumptions->ass]===I beta Exp[I beta x]];\nfree=Exp[(eps+I beta)(x-y)]/(-2(eps+I beta));\nck[\"fixed ordered source kernel limit\",FullSimplify[Limit[free,eps->0,Direction->\"FromAbove\"]-Exp[I beta(x-y)]/(-2 I beta),Assumptions->ass]===0];\nck[\"wrong free boundary sign rejected\",1/(-2 I)!=1/(2 I)];\nck[\"wrong free boundary factor rejected\",1/(-2 I)!=1/(-I)];\nck[\"below old mass domain\",!(9/2<Abs[I])];\nchecks"], "Input"]
}]
CLOSED_CONTINUATION_NOTEBOOK_END
-/

