import RWZ.ExteriorJostPhysical

namespace RWZ.ExteriorJost
open Complex

theorem vertical_speed_square {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ((σ:ℂ)*Complex.I)^2 = -1 := by
  rcases hσ with rfl|rfl <;> norm_num

theorem known_damping : 0 < (((1:ℂ)-Complex.I)*Complex.I).re := by norm_num

theorem wrong_damping_rejected : ¬ 0 ≤ (((1:ℂ)+Complex.I)*Complex.I).re := by norm_num

end RWZ.ExteriorJost

/- BEGIN_CANONICAL_WOLFRAM_NOTEBOOK
Notebook[{Cell["Exterior ray Jost: exact signs and nonzero ordered controls", "Title"], Cell["Outgoing exp(-s X), X=h+i sigma t, x=-t, z=s i sigma, W=(i sigma)^2 Q=-Q. Exact nonzero complex test W(x)=i exp(x) on x<=0. CAS identities do not prove convergence or physical bank identification.", "Text"], Cell[BoxData["ClearAll[x,u,t,s,v,q,F];\nk[x_,u_]:=(1-Exp[-2(x-u)])/2;\nf0=1; f1=Integrate[k[x,u] I Exp[u],{u,-Infinity,x},Assumptions->Element[x,Reals]];\nf2=Integrate[k[x,u] I Exp[u](f1/.x->u),{u,-Infinity,x},Assumptions->Element[x,Reals]];\nf3=Integrate[k[x,u] I Exp[u](f2/.x->u),{u,-Infinity,x},Assumptions->Element[x,Reals]];\nchecks={Re[(1-I)I]==1,Re[(1+I)I]==-1,Re[1 I]==0,I^2==-1,(-I)^2==-1,\nSimplify[f1-I Exp[x]/3]==0,Simplify[f2+Exp[2x]/24]==0,Simplify[f3+I Exp[3x]/360]==0,\nSimplify[D[Exp[-s v t] F[t],t]/(-s v Exp[-s v t])-(F[t]-F'[t]/(s v))]==0,\nSimplify[(D[Exp[-s v t]F[t],{t,2}]-(s^2 v^2+v^2 q)Exp[-s v t]F[t])/Exp[-s v t]-(F''[t]-2s v F'[t]-v^2 q F[t])]==0,\nSimplify[Abs[1-Exp[-(1+Pi I)]]-(1+Exp[-1])]==0,\nSimplify[f1-(-I Exp[x]/3)]==2 I Exp[x]/3};\nIf[!And@@checks,Print[checks];Exit[2]];\n<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"firstThree\"->{f1,f2,f3}|>"], "Input"], Cell[BoxData[RowBox[{"", RowBox[{RowBox[{"\"checks\"", "", "12"}], ",", RowBox[{"\"passed\"", "", "12"}], ",", RowBox[{"\"firstThree\"", "", RowBox[{"{", RowBox[{FractionBox[RowBox[{"", " ", SuperscriptBox["", "x"]}], "3"], ",", RowBox[{"-", FractionBox[SuperscriptBox["", RowBox[{"2", " ", "x"}]], "24"]}], ",", RowBox[{RowBox[{"-", FractionBox["1", "360"]}], " ", "", " ", SuperscriptBox["", RowBox[{"3", " ", "x"}]]}]}], "}"}]}]}], ""}]], "Output"]}]
END_CANONICAL_WOLFRAM_NOTEBOOK -/
