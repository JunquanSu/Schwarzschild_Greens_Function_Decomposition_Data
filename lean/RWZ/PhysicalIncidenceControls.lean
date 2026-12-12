import RWZ.PhysicalIncidenceDerivative
import RWZ.PhysicalIncidenceQuotient

namespace RWZ.PhysicalIncidence.Controls
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

theorem actual_boundary_incidence_nonzero : Ainc .axial 2 (by decide) (-1) Complex.I ≠ 0 :=
  Ainc_closed_nonzero .axial 2 (by decide) (Or.inr rfl) (by norm_num) Complex.I_ne_zero
    (by norm_num [damping,speed])

theorem actual_negative_anchor :
    RWZ.wronskian ((ContinuedUP.incoming .axial 2 (by decide) Complex.I).value (-3))
        (deriv (ContinuedUP.incoming .axial 2 (by decide) Complex.I).value (-3))
        (ContinuedUP.value .axial 2 (-1) Complex.I (-3))
        (ContinuedUP.first .axial 2 (-1) Complex.I (-3))/(-2*Complex.I) =
      Ainc .axial 2 (by decide) (-1) Complex.I :=
  (Ainc_at .axial 2 (by decide) (-1) Complex.I (-3)).symm

/-- Actual nonzero physical W makes the sign/factor controls nonvacuous. -/
theorem wrong_incidence_sign_factor_rejected :
    ContinuedUP.fullW .axial 2 (by decide) (-1) Complex.I/(2*Complex.I) ≠
        Ainc .axial 2 (by decide) (-1) Complex.I ∧
    ContinuedUP.fullW .axial 2 (by decide) (-1) Complex.I/(-Complex.I) ≠
        Ainc .axial 2 (by decide) (-1) Complex.I := by
  have hsign : ContinuedUP.fullW .axial 2 (by decide) (-1) Complex.I/(2*Complex.I) =
      -Ainc .axial 2 (by decide) (-1) Complex.I := by
    unfold Ainc
    field_simp
  have hfactor : ContinuedUP.fullW .axial 2 (by decide) (-1) Complex.I/(-Complex.I) =
      2*Ainc .axial 2 (by decide) (-1) Complex.I := by
    unfold Ainc
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hsign,hfactor]
  constructor
  · intro he
    apply actual_boundary_incidence_nonzero
    linear_combination -he/2
  · intro he
    apply actual_boundary_incidence_nonzero
    linear_combination he

theorem negative_third_nonresonant : HorizonNonresonant (-1/3:ℂ) := by
  intro m hm he
  have hr := congrArg Complex.re he
  have hmr : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  norm_num at hr
  linarith

theorem actual_NIA_lateral_coefficients (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun n => (Ainc p ell hell σ (strictApproach σ (-1/3) n),
        Aref p ell hell σ (strictApproach σ (-1/3) n))) atTop
      (𝓝 (Ainc p ell hell σ (-1/3),Aref p ell hell σ (-1/3))) :=
  coefficients_lateral_sequence p ell hell hσ (by norm_num)
    (by simp [damping,speed]) negative_third_nonresonant

theorem actual_NIA_lateral_nontrivial {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    NeBot (𝓝[rayDampingDomain σ] (-1/3:ℂ)) :=
  ContinuedUP.boundary_filter_nontrivial hσ (by simp [damping,speed])

/-- A genuine canonical resonance is NOT an ordinary-continuity premise. -/
theorem resonance_excluded : ¬ HorizonNonresonant (-1/2:ℂ) := by
  intro hn
  have hh := hn 1 (by omega)
  norm_num at hh

theorem strict_frequency_nonzero : (1-Complex.I:ℂ) ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  norm_num at hr

theorem actual_negative_X_connection :
    (ContinuedUP.incoming .axial 2 (by decide) (1-Complex.I)).value (-3) =
      Ainc .axial 2 (by decide) 1 (1-Complex.I)*ContinuedUP.value .axial 2 (-1) (-(1-Complex.I)) (-3)+
        Aref .axial 2 (by decide) 1 (1-Complex.I)*ContinuedUP.value .axial 2 1 (1-Complex.I) (-3) :=
  (connection_rows .axial 2 (by decide) (Or.inl rfl) strict_frequency_nonzero
    (by norm_num [damping,speed,Complex.mul_re,Complex.mul_im]) (-3)).1

theorem wrong_derivative_denominator_rejected :
    deriv (Ainc .axial 2 (by decide) 1) (1-Complex.I) ≠
      deriv (ContinuedUP.fullW .axial 2 (by decide) 1) (1-Complex.I)/(-2*(1-Complex.I)) := by
  have hs : (1-Complex.I) ∈ rayDampingDomain 1 := by
    norm_num [rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im]
  rw [Ainc_derivative .axial 2 (by decide) (Or.inl rfl) hs]
  have hW := ContinuedUP.fullW_closed_nonzero .axial 2 (by decide) (Or.inl rfl)
    (by norm_num : 0 ≤ (1-Complex.I).re) strict_frequency_nonzero
    (by norm_num [damping,speed,Complex.mul_re,Complex.mul_im])
  have hterm : ContinuedUP.fullW .axial 2 (by decide) 1 (1-Complex.I)/(2*(1-Complex.I)^2) ≠ 0 :=
    div_ne_zero hW (mul_ne_zero (by norm_num) (pow_ne_zero 2 strict_frequency_nonzero))
  intro he
  exact hterm (by linear_combination he)

theorem actual_global_source (Y : ℝ) :
    derivWithin (fun X => ContinuedUP.green .axial 2 (by decide) (-1) Complex.I X Y) (Ici Y) Y-
      derivWithin (fun X => ContinuedUP.green .axial 2 (by decide) (-1) Complex.I X Y) (Iic Y) Y = 1 :=
  source_from_incidence .axial 2 (by decide) (-1) Complex.I_ne_zero actual_boundary_incidence_nonzero Y

end RWZ.PhysicalIncidence.Controls

#print axioms RWZ.PhysicalIncidence.Controls.wrong_incidence_sign_factor_rejected
#print axioms RWZ.PhysicalIncidence.Controls.actual_NIA_lateral_coefficients
#print axioms RWZ.PhysicalIncidence.Controls.wrong_derivative_denominator_rejected
#print axioms RWZ.PhysicalIncidence.Controls.actual_global_source

/-
Retained executable saved-input Notebook; no CAS output is a Lean premise.
PHYSICAL_INCIDENCE_NOTEBOOK_BEGIN
Notebook[{
Cell["Actual physical incidence consumer: Wronskians, normalization and derivatives", "Title"],
Cell["Exact scalar algebra controls accompany the actual physical Lean declarations. H and UP in Lean are the existing canonical and ContinuedUP constructors. The free exponential model here tests Cramer signs and demonstrates why nonzero right-basis W cannot prove nonzero full IN/UP W; it does not assert an actual physical lower-bank zero. No N1 or inverse-incidence bound is supplied. Ordinary closed limits exclude canonical resonances; Cauchy remains conditional on an explicit circle bound.", "Text"],
Cell[BoxData["ClearAll[ss,x,y,aa,bb,m,kk,ww,ac];\nchecks=Association[];\nck[name_,prop_]:=(checks[name]=TrueQ[prop]);\nass=Element[{ss,aa,bb},Complexes]&&ss!=0&&aa!=0&&Element[{x,y},Reals];\ndd=Exp[ss x]; uu=Exp[-ss x]; hh=aa dd+bb uu;\nwr=FullSimplify[dd D[uu,x]-uu D[dd,x],Assumptions->ass];\ninc=FullSimplify[(hh D[uu,x]-uu D[hh,x])/(-2 ss),Assumptions->ass];\nref=FullSimplify[(dd D[hh,x]-hh D[dd,x])/(-2 ss),Assumptions->ass];\nck[\"ordered right basis W\",wr===-2 ss];\nck[\"incidence Cramer normalization\",inc===aa];\nck[\"reflected Cramer normalization\",ref===bb];\nck[\"both-row derivative connection\",FullSimplify[D[hh,x]-inc D[dd,x]-ref D[uu,x],Assumptions->ass]===0];\nck[\"anchor independent coefficient\",D[inc,x]===0];\nff=hh Exp[-ss y]/(aa(-2 ss));\nsplit=dd Exp[-ss y]/(-2 ss)+(bb/aa)uu Exp[-ss y]/(-2 ss);\nck[\"actual quotient algebra\",FullSimplify[ff-split,Assumptions->ass]===0];\nck[\"frequency derivative denominator term\",FullSimplify[D[ww[ss]/(-2 ss),ss]-Derivative[1][ww][ss]/(-2 ss)-ww[ss]/(2 ss^2),Assumptions->ass]===0];\nck[\"omitted denominator derivative rejected\",(D[(-2 ss)/(-2 ss),ss]/.ss->1)!=(-2)/(-2)];\nck[\"wrong incidence sign rejected\",FullSimplify[(-2 ss)/(2 ss),Assumptions->ass]===-1];\nck[\"wrong incidence factor rejected\",FullSimplify[(-2 ss)/(-ss),Assumptions->ass]===2];\nck[\"basis W does not imply full W nonzero\",FullSimplify[uu D[uu,x]-uu D[uu,x]]===0&&FullSimplify[wr!=0,Assumptions->ass]];\nck[\"resonance excluded\",(1+2 ss/.ss->-1/2)===0];\nck[\"ordinary negative third clearance\",FullSimplify[m-2/3>0,Assumptions->Element[m,Reals]&&m>=1]];\nck[\"s to k derivative Jacobian\",FullSimplify[D[ac[-I kk],kk]+I Derivative[1][ac][-I kk]]===0];\nchecks"], "Input"]
}]
PHYSICAL_INCIDENCE_NOTEBOOK_END
-/

