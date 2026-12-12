import RWZ.RegularizedIncidenceQuadrantControls

/-! Self-contained exact Notebook evidence. Extract the builder or saved
Notebook between the markers below; no external input or hidden session
state is needed. The native Lean theorems prove the actual families;
the saved CAS notebook independently checks normalization, pole-removal
coefficients and the deliberately corrupted signs/factors.

BEGIN_REGULARIZED_INCIDENCE_NOTEBOOK_BUILDER
cells={"ClearAll[s,h,hp,u,up,fh,gh,fu,gu,d,q,r,k,a,b,c,n,k0];\nass=Element[{s,fh,gh,fu,gu},Complexes]&&s!=0;\nw=fh(-s fu-gu)-fu(s fh+gh);\ninc=(fh(fu+gu/s)+(fh+gh/s)fu)/2;\nstateChecks={FullSimplify[w/(-2s)-inc,Assumptions->ass]===0,\n FullSimplify[(w/(-2s))/.{fh->1,fu->1,gh->0,gu->0},Assumptions->s!=0]===1,\n FullSimplify[(w/(2s))/.{fh->1,fu->1,gh->0,gu->0},Assumptions->s!=0]===-1,\n FullSimplify[(w/(-s))/.{fh->1,fu->1,gh->0,gu->0},Assumptions->s!=0]===2,\n Expand[((1+d)^2-1)-d(2+d)]===0,\n Together[(2 Exp[q] q/r)(2+2 Exp[q] q/r)-(4 Exp[q]q/r+4 Exp[2q]q^2/r^2)]===0,\n Expand[I(-I k)-k]===0,\n FullSimplify[Re[(-2-I)I]]===1,FullSimplify[Re[(-2-I)(-I)]]===-1,\n FullSimplify[Exp[-4Pi]-1,Assumptions->True]<0};\nstateBad={-1=!=1,2=!=1,Expand[((1+d)^2-1)-d(1+d)]=!=0,\n Together[(2 Exp[q]q/r)(2+2 Exp[q]q/r)-(2 Exp[q]q/r+4 Exp[2q]q^2/r^2)]=!=0,\n Expand[I(-I k)+k]=!=0,Re[(-2-I)(-I)]<0};\n{And@@stateChecks,And@@stateBad}","resChecks=Flatten[Table[Module[{z0=-I nn/2,reg,aa,cc0,cc1},\n reg=1-Exp[-4Pi k];aa=a/(k-z0)+b+c(k-z0);\n cc0=Limit[reg aa,k->z0];cc1=Limit[D[reg,k]aa+reg D[aa,k],k->z0];\n {FullSimplify[cc0-4Pi a]===0,FullSimplify[cc1-(4Pi b-8Pi^2 a)]===0,\n  FullSimplify[reg/.k->z0]===0,FullSimplify[(1+3Exp[-4Pi k])/.k->z0]===4}],{nn,1,4}]];\nresBad=Flatten[Table[Module[{z0=-I nn/2,cc0},cc0=Limit[(1-Exp[-4Pi k])(a/(k-z0)+b),k->z0];\n {FullSimplify[cc0-2Pi a]=!=0,FullSimplify[cc0]=!=0,FullSimplify[(1-Exp[-4Pi z0])b-cc0]=!=0}],{nn,1,4}]];\nClearAll[x,y];ss=-I(x+I y);mu=Exp[2Pi I ss];\ndictChecks={Expand[ComplexExpand[Re[ss]]-y]===0,\n Expand[ComplexExpand[Im[ss]]+x]===0,\n FullSimplify[mu^(-2)-Exp[-4Pi(x+I y)]]===0,\n FullSimplify[1-Exp[-4Pi I ss]-(1-Exp[-4Pi(x+I y)])]===0,\n FullSimplify[Exp[-4Pi(x+I y)]Exp[4Pi(x+I y)]-1]===0};\npositive=Join[stateChecks,resChecks,dictChecks];negative=Join[stateBad,resBad];\nformulaInputs=<|\"frequency\"->\"s=-i*k; k=i*s\", \"regularizer\"->\"1-exp(-4*pi*k)\",\n \"actualClosedUHPConstant\"->\"C(Q)=4*exp(Q)*Q+4*exp(2Q)*Q^2+1\",\n \"positiveRealAxisConstant\"->\"2*C(Q)+1\", \"positiveRealModelErrorConstant\"->\"2*C(Q)+4\",\n \"LaurentControl\"->\"A(k)=a/(k-k0)+b+c*(k-k0), k0=-i*N/2, N=1..4; all inputs explicit\",\n \"regularizedControlCoefficients\"->\"F0=4*pi*a; F1=4*pi*b-8*pi^2*a; k-residue a=i*(s-residue)\",\n \"uniformBound\"->\"M=C_good_circles+C_positive_axis+5; R0=goodRadius(J) above actual source cutoffs\",\n \"status\"->\"Both parities: holomorphic backend, axis continuity, positive-real rate and good-circle bound. RW only: NIA rate and global quadrant boundedness. No polar NIA matching or final harmonic/inverse-W result.\"|>;\n{And@@positive,And@@negative,Length[positive],Length[negative],inc}","summary=<|\"allPassed\"->(And@@positive&&And@@negative),\"positiveChecks\"->Length[positive],\"negativeControls\"->Length[negative],\"inputCells\"->3,\"messages\"->ToString[InputForm[$MessageList]],\"formulaInputs\"->formulaInputs|>;\nIf[!TrueQ[summary[\"allPassed\"]],Exit[7]];summary"};
sections={"Actual state normalization and exact free controls","Meromorphic resonances, coefficients and literal bank dictionary","Receipt and result boundary"};
outputs=Table[ToExpression[cells[[j]],InputForm],{j,Length[cells]}];
nb=Notebook[Join[{Cell["Actual regularized incidence: fourth-quadrant backend","Title"],Cell["Exact normalized incidence: (fh*(fu+gu/s)+(fh+gh/s)*fu)/2. LaTeX: a=\\frac{f_h(f_u+g_u/s)+(f_h+g_h/s)f_u}{2}. The finite Laurent control gives F_0=4*pi*a and F_1=4*pi*b-8*pi^2*a.","Text"],Cell["Definitions s=-ik, k=is; W(H,U)=H Ux-U Hx; actual bank sigma=+1. References: manuscript/rwz_wkb_readable_20261211/arc_estimates.tex lines110-158; RWZ/RegularizedIncidenceQuadrant*.lean. The symbolic Laurent polynomial is a planted control, not an assumed physical residue or N1 estimate. Native Lean proves the actual families and global RW bound independently.","Text"]},Flatten[Table[{Cell[sections[[j]],"Section"],Cell[BoxData[ToExpression["("<>cells[[j]]<>")",InputForm,Function[e,MakeBoxes[e,StandardForm],HoldAllComplete]]],"Input"],Cell[BoxData[ToBoxes[outputs[[j]],StandardForm]],"Output"]},{j,Length[cells]}],1]],WindowTitle->"Actual regularized incidence quadrant"];
Put[nb,"/tmp/regularized_incidence_quadrant_controls.nb"];
Export["/tmp/regularized_incidence_quadrant_notebook_results.json",Join[summary,<|"kernelVersion"->$VersionNumber,"positive"->positive,"negative"->negative|>],"RawJSON"];Print[summary];Exit[0];
END_REGULARIZED_INCIDENCE_NOTEBOOK_BUILDER

BEGIN_REGULARIZED_INCIDENCE_SERIALIZED_NOTEBOOK
Notebook[{Cell["Actual regularized incidence: fourth-quadrant backend", 
   "Title"], Cell["Exact normalized incidence: (fh*(fu+gu/s)+(fh+gh/s)*fu)/2. \
LaTeX: a=\\frac{f_h(f_u+g_u/s)+(f_h+g_h/s)f_u}{2}. The finite Laurent control \
gives F_0=4*pi*a and F_1=4*pi*b-8*pi^2*a.", "Text"], 
  Cell["Definitions s=-ik, k=is; W(H,U)=H Ux-U Hx; actual bank sigma=+1. \
References: manuscript/rwz_wkb_readable_20261211/arc_estimates.tex \
lines110-158; RWZ/RegularizedIncidenceQuadrant*.lean. The symbolic Laurent \
polynomial is a planted control, not an assumed physical residue or N1 \
estimate. Native Lean proves the actual families and global RW bound \
independently.", "Text"], 
  Cell["Actual state normalization and exact free controls", "Section"], 
  Cell[BoxData[RowBox[{RowBox[{"ClearAll", "[", 
        RowBox[{"s", ",", "h", ",", "hp", ",", "u", ",", "up", ",", "fh", 
          ",", "gh", ",", "fu", ",", "gu", ",", "d", ",", "q", ",", "r", ",", 
          "k", ",", "a", ",", "b", ",", "c", ",", "n", ",", "k0"}], "]"}], 
      ";", RowBox[{"ass", "=", RowBox[
         {RowBox[{RowBox[{"{", RowBox[{"s", ",", "fh", ",", "gh", ",", "fu", 
                ",", "gu"}], "}"}], "\[Element]", TemplateBox[{}, 
             "Complexes"]}], "&&", RowBox[{"s", "\[NotEqual]", "0"}]}]}], 
      ";", RowBox[{"w", "=", RowBox[
         {RowBox[{"fh", " ", RowBox[{"(", RowBox[{RowBox[{RowBox[{"-", "s"}], 
                  " ", "fu"}], "-", "gu"}], ")"}]}], "-", 
          RowBox[{"fu", " ", RowBox[{"(", RowBox[{RowBox[{"s", " ", "fh"}], 
                "+", "gh"}], ")"}]}]}]}], ";", 
      RowBox[{"inc", "=", RowBox[{FractionBox["1", "2"], " ", 
          RowBox[{"(", RowBox[{RowBox[{"fh", " ", RowBox[{"(", RowBox[
                   {"fu", "+", FractionBox["gu", "s"]}], ")"}]}], "+", 
              RowBox[{RowBox[{"(", RowBox[{"fh", "+", FractionBox["gh", 
                     "s"]}], ")"}], " ", "fu"}]}], ")"}]}]}], ";", 
      RowBox[{"stateChecks", "=", RowBox[
         {"{", RowBox[{RowBox[{RowBox[{"FullSimplify", "[", RowBox[
                 {RowBox[{RowBox[{"-", FractionBox["w", RowBox[{"2", " ", 
                         "s"}]]}], "-", "inc"}], ",", RowBox[{"Assumptions", 
                    "\[Rule]", "ass"}]}], "]"}], "===", "0"}], ",", 
            RowBox[{RowBox[{"FullSimplify", "[", RowBox[
                 {RowBox[{RowBox[{"-", FractionBox["w", RowBox[{"2", " ", 
                         "s"}]]}], "/.", "\[VeryThinSpace]", RowBox[
                     {"{", RowBox[{RowBox[{"fh", "\[Rule]", "1"}], ",", 
                        RowBox[{"fu", "\[Rule]", "1"}], ",", RowBox[{"gh", 
                          "\[Rule]", "0"}], ",", RowBox[{"gu", "\[Rule]", 
                          "0"}]}], "}"}]}], ",", RowBox[{"Assumptions", 
                    "\[Rule]", RowBox[{"s", "\[NotEqual]", "0"}]}]}], "]"}], 
              "===", "1"}], ",", RowBox[{RowBox[{"FullSimplify", "[", 
                RowBox[{RowBox[{FractionBox["w", RowBox[{"2", " ", "s"}]], 
                    "/.", "\[VeryThinSpace]", RowBox[{"{", RowBox[
                       {RowBox[{"fh", "\[Rule]", "1"}], ",", RowBox[{"fu", 
                          "\[Rule]", "1"}], ",", RowBox[{"gh", "\[Rule]", 
                          "0"}], ",", RowBox[{"gu", "\[Rule]", "0"}]}], 
                      "}"}]}], ",", RowBox[{"Assumptions", "\[Rule]", 
                    RowBox[{"s", "\[NotEqual]", "0"}]}]}], "]"}], "===", 
              RowBox[{"-", "1"}]}], ",", RowBox[{RowBox[{"FullSimplify", "[", 
                RowBox[{RowBox[{RowBox[{"-", FractionBox["w", "s"]}], "/.", 
                    "\[VeryThinSpace]", RowBox[{"{", RowBox[{RowBox[{"fh", 
                          "\[Rule]", "1"}], ",", RowBox[{"fu", "\[Rule]", 
                          "1"}], ",", RowBox[{"gh", "\[Rule]", "0"}], ",", 
                        RowBox[{"gu", "\[Rule]", "0"}]}], "}"}]}], ",", 
                  RowBox[{"Assumptions", "\[Rule]", RowBox[{"s", 
                      "\[NotEqual]", "0"}]}]}], "]"}], "===", "2"}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"(", RowBox[
                     {SuperscriptBox[RowBox[{"(", RowBox[{"1", "+", "d"}], 
                         ")"}], "2"], "-", "1"}], ")"}], "-", RowBox[
                   {"d", " ", RowBox[{"(", RowBox[{"2", "+", "d"}], 
                      ")"}]}]}], "]"}], "===", "0"}], ",", 
            RowBox[{RowBox[{"Together", "[", RowBox[{FractionBox[RowBox[
                    {RowBox[{"(", RowBox[{"2", " ", RowBox[{"Exp", "[", "q", 
                          "]"}], " ", "q"}], ")"}], " ", RowBox[{"(", 
                       RowBox[{"2", "+", FractionBox[RowBox[{"2", " ", 
                          RowBox[{"Exp", "[", "q", "]"}], " ", "q"}], "r"]}], 
                       ")"}]}], "r"], "-", RowBox[{"(", RowBox[{FractionBox[
                       RowBox[{"4", " ", RowBox[{"Exp", "[", "q", "]"}], " ", 
                         "q"}], "r"], "+", FractionBox[RowBox[{"4", " ", 
                         RowBox[{"Exp", "[", RowBox[{"2", " ", "q"}], "]"}], 
                         " ", SuperscriptBox["q", "2"]}], SuperscriptBox["r", 
                        "2"]]}], ")"}]}], "]"}], "===", "0"}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"\[ImaginaryI]", 
                    " ", RowBox[{"(", RowBox[{RowBox[{"-", "\[ImaginaryI]"}], 
                        " ", "k"}], ")"}]}], "-", "k"}], "]"}], "===", "0"}], 
            ",", RowBox[{RowBox[{"FullSimplify", "[", RowBox[{"Re", "[", 
                  RowBox[{RowBox[{"(", RowBox[{RowBox[{"-", "2"}], "-", 
                        "\[ImaginaryI]"}], ")"}], " ", "\[ImaginaryI]"}], 
                  "]"}], "]"}], "===", "1"}], ",", 
            RowBox[{RowBox[{"FullSimplify", "[", RowBox[{"Re", "[", 
                  RowBox[{RowBox[{"(", RowBox[{RowBox[{"-", "2"}], "-", 
                        "\[ImaginaryI]"}], ")"}], " ", RowBox[{"(", 
                      RowBox[{"-", "\[ImaginaryI]"}], ")"}]}], "]"}], "]"}], 
              "===", RowBox[{"-", "1"}]}], ",", RowBox[
             {RowBox[{"FullSimplify", "[", RowBox[{RowBox[{RowBox[{"Exp", 
                      "[", RowBox[{RowBox[{"-", "4"}], " ", "\[Pi]"}], "]"}], 
                    "-", "1"}], ",", RowBox[{"Assumptions", "\[Rule]", 
                    "True"}]}], "]"}], "<", "0"}]}], "}"}]}], ";", 
      RowBox[{"stateBad", "=", RowBox[
         {"{", RowBox[{RowBox[{RowBox[{"-", "1"}], "=!=", "1"}], ",", 
            RowBox[{"2", "=!=", "1"}], ",", RowBox[{RowBox[{"Expand", "[", 
                RowBox[{RowBox[{"(", RowBox[{SuperscriptBox[RowBox[{"(", 
                         RowBox[{"1", "+", "d"}], ")"}], "2"], "-", "1"}], 
                    ")"}], "-", RowBox[{"d", " ", RowBox[{"(", RowBox[
                       {"1", "+", "d"}], ")"}]}]}], "]"}], "=!=", "0"}], ",", 
            RowBox[{RowBox[{"Together", "[", RowBox[{FractionBox[RowBox[
                    {RowBox[{"(", RowBox[{"2", " ", RowBox[{"Exp", "[", "q", 
                          "]"}], " ", "q"}], ")"}], " ", RowBox[{"(", 
                       RowBox[{"2", "+", FractionBox[RowBox[{"2", " ", 
                          RowBox[{"Exp", "[", "q", "]"}], " ", "q"}], "r"]}], 
                       ")"}]}], "r"], "-", RowBox[{"(", RowBox[{FractionBox[
                       RowBox[{"2", " ", RowBox[{"Exp", "[", "q", "]"}], " ", 
                         "q"}], "r"], "+", FractionBox[RowBox[{"4", " ", 
                         RowBox[{"Exp", "[", RowBox[{"2", " ", "q"}], "]"}], 
                         " ", SuperscriptBox["q", "2"]}], SuperscriptBox["r", 
                        "2"]]}], ")"}]}], "]"}], "=!=", "0"}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"\[ImaginaryI]", 
                    " ", RowBox[{"(", RowBox[{RowBox[{"-", "\[ImaginaryI]"}], 
                        " ", "k"}], ")"}]}], "+", "k"}], "]"}], "=!=", "0"}], 
            ",", RowBox[{RowBox[{"Re", "[", RowBox[{RowBox[{"(", RowBox[
                     {RowBox[{"-", "2"}], "-", "\[ImaginaryI]"}], ")"}], " ", 
                  RowBox[{"(", RowBox[{"-", "\[ImaginaryI]"}], ")"}]}], 
                "]"}], "<", "0"}]}], "}"}]}], ";", 
      RowBox[{"{", RowBox[{RowBox[{"And", "@@", "stateChecks"}], ",", 
          RowBox[{"And", "@@", "stateBad"}]}], "}"}]}]], "Input"], 
  Cell[BoxData[RowBox[{"{", RowBox[{"True", ",", "True"}], "}"}]], "Output"], 
  Cell["Meromorphic resonances, coefficients and literal bank dictionary", 
   "Section"], 
  Cell[BoxData[RowBox[{RowBox[{"resChecks", "=", 
        RowBox[{"Flatten", "[", RowBox[{"Table", "[", 
            RowBox[{RowBox[{"Module", "[", RowBox[{RowBox[{"{", RowBox[
                     {RowBox[{"z0", "=", RowBox[{FractionBox["1", "2"], " ", 
                          RowBox[{"(", RowBox[{"-", "\[ImaginaryI]"}], ")"}], 
                          " ", "nn"}]}], ",", "reg", ",", "aa", ",", "cc0", 
                      ",", "cc1"}], "}"}], ",", RowBox[{RowBox[{"reg", "=", 
                      RowBox[{"1", "-", RowBox[{"Exp", "[", RowBox[
                          {RowBox[{"-", "4"}], " ", "\[Pi]", " ", "k"}], 
                          "]"}]}]}], ";", RowBox[{"aa", "=", RowBox[
                       {FractionBox["a", RowBox[{"k", "-", "z0"}]], "+", "b", 
                        "+", RowBox[{"c", " ", RowBox[{"(", RowBox[{"k", "-", 
                          "z0"}], ")"}]}]}]}], ";", RowBox[{"cc0", "=", 
                      RowBox[{UnderscriptBox["\[Limit]", RowBox[{"k", 
                          "\[Rule]", "z0"}]], RowBox[{"reg", " ", "aa"}]}]}], 
                    ";", RowBox[{"cc1", "=", RowBox[{UnderscriptBox[
                         "\[Limit]", RowBox[{"k", "\[Rule]", "z0"}]], 
                        RowBox[{"(", RowBox[{RowBox[{RowBox[{SubscriptBox[
                          "\[PartialD]", RowBox[{"k"}]], "reg"}], " ", 
                          "aa"}], "+", RowBox[{"reg", " ", RowBox[
                          {SubscriptBox["\[PartialD]", RowBox[{"k"}]], 
                          "aa"}]}]}], ")"}]}]}], ";", RowBox[{"{", RowBox[
                       {RowBox[{RowBox[{"FullSimplify", "[", RowBox[{"cc0", 
                          "-", RowBox[{"4", " ", "\[Pi]", " ", "a"}]}], 
                          "]"}], "===", "0"}], ",", RowBox[{RowBox[
                          {"FullSimplify", "[", RowBox[{"cc1", "-", RowBox[
                          {"(", RowBox[{RowBox[{"4", " ", "\[Pi]", " ", 
                          "b"}], "-", RowBox[{"8", " ", SuperscriptBox[
                          "\[Pi]", "2"], " ", "a"}]}], ")"}]}], "]"}], "===", 
                          "0"}], ",", RowBox[{RowBox[{"FullSimplify", "[", 
                          RowBox[{"reg", "/.", "\[VeryThinSpace]", RowBox[
                          {"k", "\[Rule]", "z0"}]}], "]"}], "===", "0"}], 
                        ",", RowBox[{RowBox[{"FullSimplify", "[", RowBox[
                          {RowBox[{"1", "+", RowBox[{"3", " ", RowBox[{"Exp", 
                          "[", RowBox[{RowBox[{"-", "4"}], " ", "\[Pi]", " ", 
                          "k"}], "]"}]}]}], "/.", "\[VeryThinSpace]", RowBox[
                          {"k", "\[Rule]", "z0"}]}], "]"}], "===", "4"}]}], 
                      "}"}]}]}], "]"}], ",", RowBox[{"{", RowBox[{"nn", ",", 
                  "1", ",", "4"}], "}"}]}], "]"}], "]"}]}], ";", 
      RowBox[{"resBad", "=", RowBox[{"Flatten", "[", 
          RowBox[{"Table", "[", RowBox[{RowBox[{"Module", "[", 
                RowBox[{RowBox[{"{", RowBox[{RowBox[{"z0", "=", RowBox[
                         {FractionBox["1", "2"], " ", RowBox[{"(", RowBox[
                          {"-", "\[ImaginaryI]"}], ")"}], " ", "nn"}]}], ",", 
                      "cc0"}], "}"}], ",", RowBox[{RowBox[{"cc0", "=", 
                      RowBox[{UnderscriptBox["\[Limit]", RowBox[{"k", 
                          "\[Rule]", "z0"}]], RowBox[{RowBox[{"(", RowBox[
                          {"1", "-", RowBox[{"Exp", "[", RowBox[{RowBox[
                          {"-", "4"}], " ", "\[Pi]", " ", "k"}], "]"}]}], 
                          ")"}], " ", RowBox[{"(", RowBox[{FractionBox["a", 
                          RowBox[{"k", "-", "z0"}]], "+", "b"}], ")"}]}]}]}], 
                    ";", RowBox[{"{", RowBox[{RowBox[{RowBox[{"FullSimplify", 
                          "[", RowBox[{"cc0", "-", RowBox[{"2", " ", "\[Pi]", 
                          " ", "a"}]}], "]"}], "=!=", "0"}], ",", RowBox[
                         {RowBox[{"FullSimplify", "[", "cc0", "]"}], "=!=", 
                          "0"}], ",", RowBox[{RowBox[{"FullSimplify", "[", 
                          RowBox[{RowBox[{RowBox[{"(", RowBox[{"1", "-", 
                          RowBox[{"Exp", "[", RowBox[{RowBox[{"-", "4"}], 
                          " ", "\[Pi]", " ", "z0"}], "]"}]}], ")"}], " ", 
                          "b"}], "-", "cc0"}], "]"}], "=!=", "0"}]}], 
                      "}"}]}]}], "]"}], ",", RowBox[{"{", RowBox[{"nn", ",", 
                  "1", ",", "4"}], "}"}]}], "]"}], "]"}]}], ";", 
      RowBox[{"ClearAll", "[", RowBox[{"x", ",", "y"}], "]"}], ";", 
      RowBox[{"ss", "=", RowBox[{RowBox[{"-", "\[ImaginaryI]"}], " ", 
          RowBox[{"(", RowBox[{"x", "+", RowBox[{"\[ImaginaryI]", " ", 
                "y"}]}], ")"}]}]}], ";", 
      RowBox[{"mu", "=", RowBox[{"Exp", "[", RowBox[{"2", " ", "\[Pi]", " ", 
            "\[ImaginaryI]", " ", "ss"}], "]"}]}], ";", 
      RowBox[{"dictChecks", "=", RowBox[
         {"{", RowBox[{RowBox[{RowBox[{"Expand", "[", RowBox[
                 {RowBox[{"ComplexExpand", "[", RowBox[{"Re", "[", "ss", 
                      "]"}], "]"}], "-", "y"}], "]"}], "===", "0"}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"ComplexExpand", 
                    "[", RowBox[{"Im", "[", "ss", "]"}], "]"}], "+", "x"}], 
                "]"}], "===", "0"}], ",", RowBox[{RowBox[{"FullSimplify", 
                "[", RowBox[{FractionBox["1", SuperscriptBox["mu", "2"]], 
                  "-", RowBox[{"Exp", "[", RowBox[{RowBox[{"-", "4"}], " ", 
                      "\[Pi]", " ", RowBox[{"(", RowBox[{"x", "+", RowBox[
                          {"\[ImaginaryI]", " ", "y"}]}], ")"}]}], "]"}]}], 
                "]"}], "===", "0"}], ",", RowBox[{RowBox[{"FullSimplify", 
                "[", RowBox[{"1", "-", RowBox[{"Exp", "[", RowBox[
                     {RowBox[{"-", "4"}], " ", "\[Pi]", " ", "\[ImaginaryI]", 
                      " ", "ss"}], "]"}], "-", RowBox[{"(", RowBox[{"1", "-", 
                      RowBox[{"Exp", "[", RowBox[{RowBox[{"-", "4"}], " ", 
                          "\[Pi]", " ", RowBox[{"(", RowBox[{"x", "+", 
                          RowBox[{"\[ImaginaryI]", " ", "y"}]}], ")"}]}], 
                        "]"}]}], ")"}]}], "]"}], "===", "0"}], ",", 
            RowBox[{RowBox[{"FullSimplify", "[", RowBox[
                 {RowBox[{RowBox[{"Exp", "[", RowBox[{RowBox[{"-", "4"}], 
                        " ", "\[Pi]", " ", RowBox[{"(", RowBox[{"x", "+", 
                          RowBox[{"\[ImaginaryI]", " ", "y"}]}], ")"}]}], 
                      "]"}], " ", RowBox[{"Exp", "[", RowBox[{"4", " ", 
                        "\[Pi]", " ", RowBox[{"(", RowBox[{"x", "+", RowBox[
                          {"\[ImaginaryI]", " ", "y"}]}], ")"}]}], "]"}]}], 
                  "-", "1"}], "]"}], "===", "0"}]}], "}"}]}], ";", 
      RowBox[{"positive", "=", RowBox[{"Join", "[", 
          RowBox[{"stateChecks", ",", "resChecks", ",", "dictChecks"}], 
          "]"}]}], ";", RowBox[{"negative", "=", 
        RowBox[{"Join", "[", RowBox[{"stateBad", ",", "resBad"}], "]"}]}], 
      ";", RowBox[{"formulaInputs", "=", RowBox[{"Association", "[", 
          RowBox[{RowBox[{"\"frequency\"", "\[Rule]", "\"s=-i*k; k=i*s\""}], 
            ",", RowBox[{"\"regularizer\"", "\[Rule]", 
              "\"1-exp(-4*pi*k)\""}], ",", RowBox[
             {"\"actualClosedUHPConstant\"", "\[Rule]", 
              "\"C(Q)=4*exp(Q)*Q+4*exp(2Q)*Q^2+1\""}], ",", 
            RowBox[{"\"positiveRealAxisConstant\"", "\[Rule]", 
              "\"2*C(Q)+1\""}], ",", RowBox[
             {"\"positiveRealModelErrorConstant\"", "\[Rule]", 
              "\"2*C(Q)+4\""}], ",", RowBox[{"\"LaurentControl\"", "\[Rule]", 
              "\"A(k)=a/(k-k0)+b+c*(k-k0), k0=-i*N/2, N=1..4; all inputs \
explicit\""}], ",", RowBox[{"\"regularizedControlCoefficients\"", "\[Rule]", 
              "\"F0=4*pi*a; F1=4*pi*b-8*pi^2*a; k-residue a=i*(s-residue)\""}]\
, ",", RowBox[{"\"uniformBound\"", "\[Rule]", "\"M=C_good_circles+C_positive_\
axis+5; R0=goodRadius(J) above actual source cutoffs\""}], ",", 
            RowBox[{"\"status\"", "\[Rule]", "\"Both parities: holomorphic \
backend, axis continuity, positive-real rate and good-circle bound. RW only: \
NIA rate and global quadrant boundedness. No polar NIA matching or final \
harmonic/inverse-W result.\""}]}], "]"}]}], ";", 
      RowBox[{"{", RowBox[{RowBox[{"And", "@@", "positive"}], ",", 
          RowBox[{"And", "@@", "negative"}], ",", 
          RowBox[{"Length", "[", "positive", "]"}], ",", 
          RowBox[{"Length", "[", "negative", "]"}], ",", "inc"}], "}"}]}]], 
   "Input"], 
  Cell[BoxData[RowBox[{"{", RowBox[{"True", ",", "True", ",", "31", ",", 
        "18", ",", RowBox[{FractionBox["1", "2"], " ", 
          RowBox[{"(", RowBox[{RowBox[{"fu", " ", RowBox[{"(", RowBox[
                   {"fh", "+", FractionBox["gh", "s"]}], ")"}]}], "+", 
              RowBox[{"fh", " ", RowBox[{"(", RowBox[{"fu", "+", FractionBox[
                     "gu", "s"]}], ")"}]}]}], ")"}]}]}], "}"}]], "Output"], 
  Cell["Receipt and result boundary", "Section"], 
  Cell[BoxData[RowBox[{RowBox[{"summary", "=", 
        RowBox[{"Association", "[", RowBox[{RowBox[{"\"allPassed\"", 
              "\[Rule]", RowBox[{RowBox[{"And", "@@", "positive"}], "&&", 
                RowBox[{"And", "@@", "negative"}]}]}], ",", 
            RowBox[{"\"positiveChecks\"", "\[Rule]", RowBox[{"Length", "[", 
                "positive", "]"}]}], ",", RowBox[{"\"negativeControls\"", 
              "\[Rule]", RowBox[{"Length", "[", "negative", "]"}]}], ",", 
            RowBox[{"\"inputCells\"", "\[Rule]", "3"}], ",", 
            RowBox[{"\"messages\"", "\[Rule]", RowBox[{"ToString", "[", 
                InterpretationBox[StyleBox["$MessageList", 
                  ShowStringCharacters -> True, NumberMarks -> True], 
                 InputForm[$MessageList], Editable -> True, AutoDelete -> 
                  True], "]"}]}], ",", RowBox[{"\"formulaInputs\"", 
              "\[Rule]", "formulaInputs"}]}], "]"}]}], ";", 
      RowBox[{"If", "[", RowBox[{RowBox[{"!", RowBox[{"TrueQ", "[", 
              RowBox[{"summary", "[", "\"allPassed\"", "]"}], "]"}]}], ",", 
          RowBox[{"Exit", "[", "7", "]"}]}], "]"}], ";", "summary"}]], 
   "Input"], Cell[BoxData[RowBox[{"\[LeftAssociation]", 
      RowBox[{RowBox[{"\"allPassed\"", "\[Rule]", "True"}], ",", 
        RowBox[{"\"positiveChecks\"", "\[Rule]", "31"}], ",", 
        RowBox[{"\"negativeControls\"", "\[Rule]", "18"}], ",", 
        RowBox[{"\"inputCells\"", "\[Rule]", "3"}], ",", 
        RowBox[{"\"messages\"", "\[Rule]", "\"{}\""}], ",", 
        RowBox[{"\"formulaInputs\"", "\[Rule]", RowBox[{"\[LeftAssociation]", 
            RowBox[{RowBox[{"\"frequency\"", "\[Rule]", 
                "\"s=-i*k; k=i*s\""}], ",", RowBox[{"\"regularizer\"", 
                "\[Rule]", "\"1-exp(-4*pi*k)\""}], ",", RowBox[{
                "\"actualClosedUHPConstant\"", "\[Rule]", 
                "\"C(Q)=4*exp(Q)*Q+4*exp(2Q)*Q^2+1\""}], ",", 
              RowBox[{"\"positiveRealAxisConstant\"", "\[Rule]", 
                "\"2*C(Q)+1\""}], ",", RowBox[{
                "\"positiveRealModelErrorConstant\"", "\[Rule]", 
                "\"2*C(Q)+4\""}], ",", RowBox[{"\"LaurentControl\"", 
                "\[Rule]", "\"A(k)=a/(k-k0)+b+c*(k-k0), k0=-i*N/2, N=1..4; \
all inputs explicit\""}], ",", RowBox[{"\"regularizedControlCoefficients\"", 
                "\[Rule]", "\"F0=4*pi*a; F1=4*pi*b-8*pi^2*a; k-residue \
a=i*(s-residue)\""}], ",", RowBox[{"\"uniformBound\"", "\[Rule]", "\"M=C_good\
_circles+C_positive_axis+5; R0=goodRadius(J) above actual source cutoffs\""}]\
, ",", RowBox[{"\"status\"", "\[Rule]", "\"Both parities: holomorphic \
backend, axis continuity, positive-real rate and good-circle bound. RW only: \
NIA rate and global quadrant boundedness. No polar NIA matching or final \
harmonic/inverse-W result.\""}]}], "\[RightAssociation]"}]}]}], 
      "\[RightAssociation]"}]], "Output"]}, 
 WindowTitle -> "Actual regularized incidence quadrant"]

END_REGULARIZED_INCIDENCE_SERIALIZED_NOTEBOOK
-/
