import RWZ.SpecialFrequencyBankDerivatives

/-! Saved-input exact Notebook:
Notebook[{
 Cell["Actual AS bank-derivative fixed geometry and phase controls", "Title"],
 Cell["h=1,B=farHeight+1,eta=-1/8,s=-4. The rho/log sheet, actual Jost overlap, uniform local-disk analyticity and finite-X propagation are proved in Lean, not by these algebra controls. The high-R sufficient cutoff is deliberately inapplicable here. The derivative of physical row(-s)*row2 includes the phase derivative. A double zero at4 is a control against inferring qprime(4) nonzero merely from q(4)=0; no physical nonzero derivative is supplied or claimed.", "Text"],
 Cell[BoxData["ClearAll[u,v,s,sig,b,z,n0,n1,nR,nL,d,phase,q,checks,corners];\nphase[s_,sig_]:=s(-1/8+I sig);\ncorners=Table[ComplexExpand[Re[phase[-4+uu+I vv,ss]]],{uu,{-1/8,1/8}},{vv,{-1/8,1/8}},{ss,{-1,1}}];\nq[s_]:=(s-4)^2;\nchecks={ComplexExpand[Re[phase[-4,1]]]==1/2,\n ComplexExpand[Re[phase[-4,-1]]]==1/2,\n Min[Flatten[corners]]==23/64,23/64>1/4,\n (1/8)^2+1==65/64,65/64<4,\n 8(1+1/8)==9,!(9<=4),\n FullSimplify[(-s)(z/(-s))-z,Assumptions->s!=0]==0,\n (D[-s*s,s]/.s->-4)==8,\n ((-s)D[s,s]/.s->-4)==4,\n Expand[(1+I sig b)-I sig b]==1,\n Together[(nR/8+n0/64)-(nL/8+n0/64)-(nR-nL)/8]==0,\n q[4]==0,(D[q[s],s]/.s->4)==0,\n Together[Limit[(n0+n1 d)/(16-(-4+d)^2)-(n0/8)/d,d->0]-n1/8-n0/64]==0};\nIf[!TrueQ[And@@checks],Print[InputForm[MapIndexed[{First[#2],#1}&,checks]]];Exit[2]];\nPrint[InputForm[<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"ASdamping\"->1/2,\"boxDampingMinimum\"->Min[Flatten[corners]],\"diskRadius\"->1/8,\"wrongHighCutoff\"->9,\"physicalRowDerivative\"->8,\"omittedPhaseDerivative\"->4,\"doubleZeroDerivative\"->0|>]];Quit[]"], "Input"],
 Cell[BoxData["InputForm[<|\"checks\" -> 16, \"passed\" -> 16, \"ASdamping\" -> 1/2, \"boxDampingMinimum\" -> 23/64, \"diskRadius\" -> 1/8, \"wrongHighCutoff\" -> 9, \"physicalRowDerivative\" -> 8, \"omittedPhaseDerivative\" -> 4, \"doubleZeroDerivative\" -> 0|>]"], "Output"]
}]
-/
namespace RWZ

theorem bank_derivative_control_no_high_cutoff : ¬ 8*((1/8:ℝ)+1) ≤ 4 := by norm_num

theorem bank_derivative_control_wrong_tilt :
    (ExteriorCollar.damping (-4) (1/8) 1).re = -1/2 := by
  norm_num [ExteriorCollar.damping,ExteriorCollar.speed,Complex.mul_re]

theorem bank_derivative_control_phase : HasDerivAt (fun s : ℂ => -s*s) 8 (-4) := by
  convert ((hasDerivAt_id (-4:ℂ)).neg).mul (hasDerivAt_id (-4:ℂ)) using 1 <;> norm_num

theorem bank_derivative_control_double_zero :
    ((4:ℂ)-4)^2 = 0 ∧ deriv (fun s : ℂ => (s-4)^2) 4 = 0 := by
  constructor
  · norm_num
  · have hd := ((hasDerivAt_id (4:ℂ)).sub_const 4).pow 2
    norm_num at hd
    exact hd.deriv

end RWZ
