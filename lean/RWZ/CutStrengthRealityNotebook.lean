import RWZ.CutStrengthRealityControls

/-!
Self-contained saved-input Mathematica Notebook builder/evaluator.
Kernel receipts and exact serialized Notebook are in CUT_STRENGTH_REALITY_SCOPE.md.
CAS controls are not Lean proof inputs.

CUT_REALITY_NOTEBOOK_BEGIN
(* Self-contained exact controls. Bank frame is synthetic, never an
actual evaluated q. Actual conjugacy and parity are separately Lean-proved.
Literal convention: sigma+1=right=Dminus; sigma-1=left=Dplus;
qP=W[rightDOWN,leftDOWN]/(-2nu); qN=Re[I qP]. *)
cells={"ClearAll[ww,dr,dl,ur,ul,nu,qp,qn,up,upp,positive,negative,dd,ga,uc,zr,zl,qpz,qnz,sa,kn,rwq,zq,rho];\nww[f_,fp_,g_,gp_]:=Together[f gp-g fp];\ndr={1+I,-2-3I}; dl=Conjugate[dr]; nu=3/2; up=3; upp=-9;\nqp=ww[dr[[1]],dr[[2]],dl[[1]],dl[[2]]]/(-2nu); qn=Re[I qp];\npositive={Conjugate[dr]===dl,Conjugate[dr[[2]]]===dl[[2]],ww[dr[[1]],dr[[2]],dl[[1]],dl[[2]]]===2I,\n qp===-2I/3,Conjugate[qp]===-qp,Re[qp]===0,qn===2/3,I qp===qn,\n dr[[1]]-dl[[1]]===I qn up,dr[[2]]-dl[[2]]===I qn upp,\n ww[dr[[1]],dr[[2]],up,upp]===-3,ww[dl[[1]],dl[[2]],up,upp]===-3,\n ww[dr[[1]],dr[[2]],dr[[1]],dr[[2]]]===0,\n ww[dl[[1]],dl[[2]],dr[[1]],dr[[2]]]/(-2nu)===-qp};\nnegative={ww[dr[[1]],dr[[2]],up,upp]/(-2nu)=!=qp,\n ww[dr[[1]],dr[[2]],dl[[1]],dl[[2]]]/(-nu)=!=qp,\n ww[dl[[1]],dl[[2]],dr[[1]],dr[[2]]]/(-2nu)=!=qp,qp=!=qn,\n dr[[1]]-dl[[1]]=!=-I qn up,dr[[2]]-dl[[2]]=!=-I qn upp,\n Re[ww[dr[[1]],dr[[2]],dl[[1]],dr[[2]]]/(-2nu)]=!=0};\n<|\"bankChecks\"->Count[positive,True],\"bankCorruptions\"->Count[negative,True]|>", "ClearAll[f,fp,g,gp,a,b,c,safeRatio];\ndd[v_,a_,b_,c_]:={v[[2]]+a v[[1]],(a^2-b^2+c^2) v[[1]]+a v[[2]]};\npositive=Join[positive,{Together[ww@@Join[dd[{f,fp},a,b,c],dd[{g,gp},a,b,c]]-(b^2-c^2)ww[f,fp,g,gp]]===0}];\nga=4; uc=2; zr=dd[dr,uc,ga,nu]/(ga+nu); zl=dd[dl,uc,ga,nu]/(ga+nu);\nqpz=ww@@Join[zr,zl]/(-2nu); qnz=Re[I qpz];\nsafeRatio[a_,b_]:=If[TrueQ[b==0],Missing[\"ZeroDenominator\"],a/b];\npositive=Join[positive,{qpz===(ga-nu)/(ga+nu) qp,qnz===(ga-nu)/(ga+nu)qn,qnz===10/33,\n (4-1)/(4+1)===3/5,(ga+ga)===8,(ga-ga)/(ga+ga)===0,\n ww@@Join[dd[dr,uc,ga,ga]/(ga+ga),dd[dl,uc,ga,ga]/(ga+ga)]===0,\n dd[{1,-uc},uc,ga,ga]==={0,0},safeRatio[ga-ga,ga-ga]===Missing[\"ZeroDenominator\"]}];\nnegative=Join[negative,{Together[ww@@Join[dd[dr,uc,ga,nu],dd[dl,uc,ga,nu]]-(ga^2+nu^2)ww@@Join[dr,dl]]=!=0,\n qpz=!=(ga+nu)/(ga-nu)qp,safeRatio[ga-ga,ga-ga]=!=1}];\n<|\"known\"->Count[positive,True],\"corrupted\"->Count[negative,True]|>", "kn[a_,b_]:=(1-Exp[-2 a I b])/(2 a I b);\nrwq[a_,r_]:=(r-1)(a r-3)/r^4;\nzq[a_,r_]:=(r-1)(8a^2(a+1)r^3+12a^2 r^2+18a r+9)/(r^4(2a r+3)^2);\nrho=3+2I;\npositive=Join[positive,{Together[rwq[6,Conjugate[rho]]-Conjugate[rwq[6,rho]]]===0,\n Together[zq[2,Conjugate[rho]]-Conjugate[zq[2,rho]]]===0,\n FullSimplify[kn[2,-1]==Conjugate[kn[2,1]]],\n (-Exp[-2]/(-I))===Conjugate[-Exp[-2]/I]}];\nnegative=Join[negative,{(-Exp[-2]/I)=!=Conjugate[-Exp[-2]/I],\n Together[kn[2,1]-(1-Exp[-4I])/(2I)]=!=0}];\nsummary=<|\"positiveChecks\"->Length[positive],\"positivePassed\"->Count[positive,True],\n \"negativeChecks\"->Length[negative],\"negativeRejected\"->Count[negative,True],\n \"allPassed\"->TrueQ[And@@Join[positive,negative]]|>;\nIf[!TrueQ[summary[\"allPassed\"]],Print[{positive,negative}];Exit[7]];summary"};
outputs=Table[ToExpression[cells[[j]],InputForm],{j,Length[cells]}];
nb=Notebook[Join[{Cell["Actual bank reality and parity: exact controls","Title"],
 Cell["Self-contained saved inputs; producer controls, not additional Lean assumptions.","Text"]},
 Flatten[Table[{Cell[BoxData[ToExpression["("<>cells[[j]]<>")",InputForm,Function[e,MakeBoxes[e,StandardForm],HoldAllComplete]]],"Input"],
 Cell[BoxData[ToBoxes[outputs[[j]],StandardForm]],"Output"]},{j,Length[cells]}],1]],
 WindowTitle->"CutStrengthReality exact controls"];
Put[nb,"/tmp/cut_strength_reality_controls.nb"];
Export["/tmp/cut_strength_reality_cas_results.json",Join[summary,<|"inputCells"->Length[cells],
 "kernelVersion"->$VersionNumber,"positive"->positive,"negative"->negative|>],"RawJSON"];
Print[summary];Exit[0];
CUT_REALITY_NOTEBOOK_END
-/
