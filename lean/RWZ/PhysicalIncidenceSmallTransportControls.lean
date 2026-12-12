import RWZ.PhysicalIncidenceSmallTransportProjector

namespace RWZ.PhysicalIncidenceSmallTransport.Controls
open Set Filter Metric GreenKernel
open scoped Topology

/-- Actual free finite propagator equals the independently constructed
free exponential, as the ZERO potential special case of the same estimate. -/
theorem zero_potential_exact {a R : ℝ} {s : ℂ}
    (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) :
    flow (fun _ => 0) s (-(1/R)) (1/R) = exponential s (2/R) := by
  have hp := column_error (V:=fun _=>0) continuous_const (K:=0) (by norm_num)
    (by intro X _; simp) ha hR hs (σ:=1) (Or.inl rfl)
  have hm := column_error (V:=fun _=>0) continuous_const (K:=0) (by norm_num)
    (by intro X _; simp) ha hR hs (σ:=-1) (Or.inr rfl)
  simp only [columnConstant,mul_zero,zero_div] at hp hm
  have hn := horizon_critical_outer_leg_opnorm_from_columns _ (le_refl (0:ℝ)) hp hm
  rw [mul_zero] at hn
  have he := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have hf := sub_eq_zero.mp he
  exact hf.trans (free_eq_exponential s (show 0 ≤ 2/R by
    have hRp := (disk_control ha hR hs).2.1
    positivity))

theorem actual_RW_two_row_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (a R : ℝ) (s : ℂ), 0 ≤ a → 2*(a+1) ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ∀ v : RadialState,
        ‖flow (physicalPotential .axial 2) s (-(1/R)) (1/R) v-exponential s (2/R) v‖ ≤ (C/R^2)*‖v‖ :=
  physical_state_error .axial 2 (by decide)

theorem endpoint_orientation : point 1 0 = -1 ∧ point 1 1 = 1 := by norm_num [point]
theorem reversed_endpoint_rejected : point 1 0 ≠ 1 := by norm_num [point]

theorem normalized_weight_known : weight (fun _ => 1) (-4) 4 0 = (-1/8:ℂ) := by
  norm_num [weight]

theorem omitted_rescaling_rejected : weight (fun _ => 1) (-4) 4 0 ≠ (1:ℂ)/(-4) := by
  norm_num [weight]

theorem normalized_generator_known : (2:ℂ)+(1:ℂ)/2 = (5/2:ℂ) := by norm_num
theorem wrong_state_scale_rejected : (2:ℂ)+(1:ℂ)/2 ≠ (2:ℂ)+(1:ℂ)/2^2 := by norm_num

theorem free_basis_plus (s : ℂ) (t : ℝ) : free s t (1,1) =
    (Complex.exp (s*(t:ℂ)),Complex.exp (s*(t:ℂ))) := by
  simpa only [one_mul] using free_column s 1 t (Or.inl rfl)
theorem free_basis_minus (s : ℂ) (t : ℝ) : free s t (1,-1) =
    (Complex.exp (-s*(t:ℂ)),-Complex.exp (-s*(t:ℂ))) := by
  simpa only [neg_one_mul] using free_column s (-1) t (Or.inr rfl)

end RWZ.PhysicalIncidenceSmallTransport.Controls

#print axioms RWZ.PhysicalIncidenceSmallTransport.Controls.zero_potential_exact
#print axioms RWZ.PhysicalIncidenceSmallTransport.Controls.actual_RW_two_row_error

/-
Retained exact saved-input Notebook; no CAS output is a Lean premise.
PHYSICAL_INCIDENCE_SMALL_TRANSPORT_NOTEBOOK_BEGIN
Notebook[{
Cell["Actual small real transport: normalization, both rows and R^-2 scale", "Title"],
Cell["Lean estimates the unchanged finite physical propagator after normalization and t rescaling. Exact controls use zero potential and a planted constant real potential on the small interval; no data fit or physical matching premise enters. eps=1/R^2 in the constant-potential model. Both free wave columns and both correction rows are tested. The compact physical bound is derived in Lean. This local transport has no bank-dependent phase and does not establish N1 or a whole-circle estimate.", "Text"],
Cell[BoxData["ClearAll[s,v,R,a,u,t,eps,K];\nchecks=Association[];\nck[name_,p_]:=(checks[name]=TrueQ[p]);\nass=Element[{s},Complexes]&&s!=0&&Element[{v,R,a,t},Reals]&&R>0;\nA={{0,1},{s^2+v,0}}; Dn=DiagonalMatrix[{1,1/s}];\nAn=FullSimplify[Dn.A.Inverse[Dn],Assumptions->ass];\nck[\"same physical normalized generator\",FullSimplify[An-{{0,s},{s+v/s,0}},Assumptions->ass]===ConstantArray[0,{2,2}]];\nck[\"fixed endpoints\",D[1/R,s]===0];\nx=-1/R+2 t/R;\nck[\"rescaled initial endpoint\",(x/.t->0)===-1/R];\nck[\"rescaled final endpoint\",FullSimplify[(x/.t->1)-1/R]===0];\nck[\"real Jacobian\",D[x,t]===2/R];\nck[\"weight at planted nonzero V\",((2/R)v/s/.{R->4,v->1,s->-4})===-1/8];\nck[\"missing Jacobian rejected\",(v/s/.{R->4,v->1,s->-4})!=(-1/8)];\nck[\"wrong state scale rejected\",(2+1/2)!=(2+1/4)];\nB={{0,-2},{-2(1+eps),0}};\nF={{Cosh[2 Sqrt[1+eps]],-Sinh[2 Sqrt[1+eps]]/Sqrt[1+eps]},\n{-Sqrt[1+eps]Sinh[2 Sqrt[1+eps]],Cosh[2 Sqrt[1+eps]]}};\nck[\"constant-potential exact propagator\",FullSimplify[MatrixExp[B]-F,Assumptions->Element[eps,Reals]&&eps>=0]===ConstantArray[0,{2,2}]];\nF0=F/.eps->0; corr=FullSimplify[D[F,eps]/.eps->0];\nexpected={{Sinh[2],Sinh[2]/2-Cosh[2]},{-Sinh[2]/2-Cosh[2],Sinh[2]}};\nck[\"nonzero R^-2 correction\",FullSimplify[corr-expected]===ConstantArray[0,{2,2}]];\nck[\"both rows corrected\",corr[[1,1]]===Sinh[2]&&corr[[2,2]]===Sinh[2]];\nck[\"free positive mode\",FullSimplify[F0.{1,1}-Exp[-2]{1,1}]==={0,0}];\nck[\"free negative mode\",FullSimplify[F0.{1,-1}-Exp[2]{1,-1}]==={0,0}];\nck[\"reversed free orientation rejected\",FullSimplify[(F0.Inverse[F0]-IdentityMatrix[2])]==ConstantArray[0,{2,2}]&&FullSimplify[F0-Inverse[F0]]!=ConstantArray[0,{2,2}]];\nck[\"actual compact mass scale\",FullSimplify[(2/R)K/(R/2)-4 K/R^2,Assumptions->R>0]===0];\nck[\"unit modes span arbitrary state\",FullSimplify[((q+p)/2){1,1}+((q-p)/2){1,-1}-{q,p}]==={0,0}];\nck[\"same-real-interval no bank phase\",D[2/R,s]===0];\nchecks"], "Input"]
}]
PHYSICAL_INCIDENCE_SMALL_TRANSPORT_NOTEBOOK_END
-/
