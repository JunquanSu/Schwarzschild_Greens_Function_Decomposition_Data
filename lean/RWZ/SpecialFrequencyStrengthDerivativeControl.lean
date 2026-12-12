import RWZ.SpecialFrequencyStrengthDerivative

/-! Embedded self-contained Notebook, exact inputs and saved output.
CAS validates algebra, NOT actual bank homotopy or endpoint interchange.
Notebook[{
 Cell["AS physical strength derivative: density and residue controls", "Title"],
 Cell["Frozen coP/coA/P9 are copied explicitly and their exact identity is checked before the ODE. With X=r+Log(r-1) on the physical exterior, the AS outgoing solution is exp(4r)P9/[r(r-1)^4]. The suggested cancellation to exp(4r)P9/r is deliberately falsified. No fit or decimal input is used.", "Text"],
 Cell["The literature comparison uses gr-qc/0001032v1 Sec V D eqs(5.4)-(5.5) and gr-qc/0301018v4 eq(6). Their right-minus-left convention agrees with q=Delta g/(i g_positive). The printed numerical formula is an arithmetic cross-check, not an axiom or proof of actual physical bank identification. The candidate clockwise upper-minus-lower integral has Delta J=-2 pi i sum residues; combining Wvariation=-8 Delta J and actual jet W=8 i qprime would give qprime=2 pi sum residues. Proving this exact path identity for the frozen germs remains OPEN.", "Text"],
 Cell[BoxData["ClearAll[r,v,p,old,dx,u,wrong,den,res0,res1,ser0,ser1,qp,paper,ck,checks,h,hp,g,gp,d,dp,q,nu,ur,vr,pot];\nchecks=Association[];ck[name_,prop_]:=(checks[name]=TrueQ[prop]);\np=-1164765/524288+1941275r/131072-388255r^2/8192+388255r^3/4096-132149r^4/1024+31345r^5/256-80r^6+275r^7/8-35r^8/4+r^9;\nold=524288+771549v-574941v^2+378333v^3-212445v^4+97245v^5-33885v^6+7965v^7-945v^8;\nck[\"frozen coR identifies P9\",Together[-1164765/(524288r)+(old/.v->1/(r-1))/524288-p/(r(r-1)^8)]===0];\ndx[f_]:=(r-1)/r D[f,r];u=Exp[4r]p/(r(r-1)^4);wrong=Exp[4r]p/r;\nck[\"actual RW ODE\",Together[(dx[dx[u]]-(16+(r-1)(6r-3)/r^4)u)/Exp[4r]]===0];\nck[\"proposed cancellation fails ODE\",Together[((dx[dx[wrong]]-(16+(r-1)(6r-3)/r^4)wrong)/Exp[4r])/.r->3]=!=0];\nck[\"P9 zero\",(p/.r->0)===-1164765/524288];ck[\"P9 horizon nonzero\",(p/.r->1)===-945/524288];\nden=Exp[8r]p^2/(r(r-1)^9);\nck[\"actual squared measure\",Together[u^2*r/(r-1)-den]===0];\nck[\"wrong squared measure rejected\",Together[(den-Exp[8r]p^2/(r(r-1)))/Exp[8r]/.r->3]=!=0];\nres0=Residue[den,{r,0}];res1=Residue[den,{r,1}];\nck[\"residue zero exact\",res0===-1356677505225/274877906944];\nck[\"residue one exact\",Together[res1/Exp[8]+94501215/274877906944]===0];\nser0=Together[SeriesCoefficient[den,{r,0,-1}]];ser1=Together[SeriesCoefficient[den,{r,1,-1}]];\nck[\"Laurent coefficient zero\",Together[ser0-res0]===0];ck[\"Laurent coefficient one\",Together[ser1-res1]===0];\nck[\"order eight analytic derivative\",Together[(D[Exp[8r]p^2/r,{r,8}]/8!/.r->1)-res1]===0];\nqp=Together[2Pi(res0+res1)];paper=-45Pi(2100027Exp[8]+30148389005)/137438953472;\nck[\"primary eq6 arithmetic match only\",Together[qp-paper]===0];\nck[\"both residues strictly negative\",res0<0&&res1<0];\nck[\"omitting r0 rejected\",Together[2Pi res1-paper]=!=0];ck[\"omitting r1 rejected\",Together[2Pi res0-paper]=!=0];\nck[\"opposite orientation rejected\",Together[-qp-paper]=!=0];ck[\"extra eight rejected\",Together[8qp-paper]=!=0];\nck[\"variation sign\",Expand[ur vr+u((16+pot)g-8u)-g((16+pot)u)-vr ur+8u^2]===0];\nck[\"conditional contour normalization\",Together[-8(-2Pi I(res0+res1))-8I qp]===0];\nck[\"source plus one Green identity\",Expand[(g+I q d)(h gp-g hp)-g((h gp-g hp)+I q(h dp-d hp))-I q h(d gp-g dp)]===0];\nck[\"zero does not imply simple\",(D[(nu-4)^2,nu]/.nu->4)===0];\nIf[!TrueQ[And@@Values[checks]],Print[InputForm[checks]];Exit[2]];\nPrint[InputForm[<|\"checks\"->Length[checks],\"passed\"->Count[Values[checks],True],\"residue0\"->res0,\"residue1\"->res1,\"conditionalSlope\"->qp,\"actualStokesIdentification\"->\"OPEN\"|>]];Quit[]"], "Input"],
 Cell[BoxData["InputForm[<|\"checks\" -> 22, \"passed\" -> 22, \"residue0\" -> -1356677505225/274877906944, \"residue1\" -> (-94501215*E^8)/274877906944, \"conditionalSlope\" -> (-45*(30148389005 + 2100027*E^8)*Pi)/137438953472, \"actualStokesIdentification\" -> \"OPEN\"|>]"], "Output"]
}]
-/
namespace RWZ

/-- A double zero is compatible with the available zeroth-order cut fact. -/
theorem strength_derivative_control_double_zero :
    ((fun ν:ℝ => (ν-4)^2) 4)=0 ∧ HasDerivAt (fun ν:ℝ => (ν-4)^2) 0 4 := by
  constructor
  · norm_num
  · convert ((hasDerivAt_id (4:ℝ)).sub_const 4).pow 2 using 1 <;> norm_num

theorem strength_derivative_control_normalized_W :
    wronskian (4:ℂ) 22 (-Complex.I/2) (-3*Complex.I/4)=8*Complex.I := by
  norm_num [wronskian]
  ring

theorem strength_derivative_control_wrong_sign :
    wronskian (4:ℂ) 22 (-Complex.I/2) (-3*Complex.I/4) ≠ -8*Complex.I := by
  rw [strength_derivative_control_normalized_W]
  norm_num [Complex.ext_iff]

theorem strength_derivative_control_missing_quarter :
    wronskian (4:ℂ) 22 (-2*Complex.I) (-3*Complex.I) ≠ 8*Complex.I := by
  norm_num [wronskian,Complex.ext_iff]

end RWZ
