import RWZ.LambertPhysical
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace RWZ

theorem exterior_inverse_height_numerator (b s c : ℝ) (hsc : s^2+c^2=1) :
    b^2+2*b*s*c+s^2 = (b+s*c)^2+s^4 := by
  linear_combination -s^2*hsc

theorem exterior_inverse_height_numerator_pos {b s c : ℝ} (hs : 0 < s)
    (hsc : s^2+c^2=1) : 0 < b^2+2*b*s*c+s^2 := by
  rw [exterior_inverse_height_numerator b s c hsc]
  positivity

end RWZ

/- BEGIN_CANONICAL_WOLFRAM_NOTEBOOK
Notebook[{Cell["Exterior tortoise inverse: exact controls", "Title"], Cell["Principal radial Log; b>0, 0<yy-b<Pi. yy=Pi is a separate endpoint. Source: readable Appendix A / arc_estimates.tex, and old arcs SOURCE_MAP. CAS checks do not prove inverse existence or tail bounds.", "Text"], Cell[BoxData["ClearAll[b,yy,ph,c,r,L,lam,a,bb,eta,tt,z]; h=1+b Cot[yy-b]+Log[b/Sin[yy-b]];\nd=(b^2+2 b Sin[yy-b] Cos[yy-b]+Sin[yy-b]^2)/(b Sin[yy-b]^2);\nqR=(r-1)(L r-3)/r^4; qZ=(r-1)(8 lam^2(lam+1)r^3+12 lam^2 r^2+18 lam r+9)/(r^4(2 lam r+3)^2);\nchecks={FullSimplify[D[h,b]-d]==0,FullSimplify[(b+Sin[ph]Cos[ph])^2+Sin[ph]^4-(b^2+2 b Sin[ph]Cos[ph]+Sin[ph]^2)]==0,\nLimit[1-b Cot[b]+Log[b/Sin[b]],b->0,Direction->\"FromAbove\"]==0,\nSeriesCoefficient[1-b Cot[b]+Log[b/Sin[b]],{b,0,2}]==1/2,SeriesCoefficient[1-b Cot[b]+Log[b/Sin[b]],{b,0,4}]==1/36,SeriesCoefficient[1-b Cot[b]+Log[b/Sin[b]],{b,0,6}]==1/405,\nSeriesCoefficient[1+(r-1)Exp[r],{r,0,2}]==1/2,SeriesCoefficient[1+(r-1)Exp[r],{r,0,3}]==1/3,SeriesCoefficient[1+(r-1)Exp[r],{r,0,4}]==1/8,\nFullSimplify[D[Log[1+c]-c,c]+c/(1+c)]==0,\nSimplify[(D[h,b]-(b^2-2 b Sin[yy-b]Cos[yy-b]+Sin[yy-b]^2)/(b Sin[yy-b]^2))/.{b->1,yy->1+Pi/4}]==4,\nLimit[r^2 qR,r->Infinity]==L,FullSimplify[Limit[r^2 qZ,r->Infinity],Assumptions->lam>0]==2(lam+1),\nSimplify[Re[a+I bb+(-eta+I)tt]/.{tt->(a+1)/eta},Assumptions->Element[{a,bb,eta},Reals]&&eta>0]==-1,Simplify[Exp[z+2 Pi I]-Exp[z]]==0};\nIf[!And@@checks,Print[checks];Exit[2]];\n<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"criticalHeight\"->Normal[Series[1-b Cot[b]+Log[b/Sin[b]],{b,0,6}]]|>"], "Input"], Cell[BoxData[RowBox[{"", RowBox[{RowBox[{"\"checks\"", "", "15"}], ",", RowBox[{"\"passed\"", "", "15"}], ",", RowBox[{"\"criticalHeight\"", "", RowBox[{FractionBox[SuperscriptBox["b", "2"], "2"], "+", FractionBox[SuperscriptBox["b", "4"], "36"], "+", FractionBox[SuperscriptBox["b", "6"], "405"]}]}]}], ""}]], "Output"]}]
END_CANONICAL_WOLFRAM_NOTEBOOK -/
