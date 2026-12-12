import RWZ.GeneralASPrimitiveControls

/-!
Self-contained exact Mathematica Notebook. Extract the builder between the
markers to /tmp/general_as_primitive_notebook.wl and run the installed kernel.
The serialized Notebook contains 3 executable input cells and their outputs.
Fresh-kernel replay reads those boxes, not the builder or a warm definition.
The exact general input formulas are retained even though only ell=2,3,4
are independent CAS controls; Lean proves every integer ell>=2.
General actual normalized UP and nonzero Omega(1) are OPEN.

BEGIN_GENERAL_AS_NOTEBOOK_BUILDER
cells={"ClearAll[ell,ll,bb,nn,aa,t,r,pj,makeCase];\npj[n_,a_,j_]:=Sum[If[0<=j-k<=n-1,Binomial[3,k] a^(3-k) Binomial[n-1,j-k] (a-1)^(n-1-j+k),0],{k,0,3}];\nmakeCase[e_]:=Module[{l,b,n,a,pp,pv,qv,qq,acc,back,explicit,co,pa,c,bal,prim,wrongInv,wrongPrim},\nl=e(e+1);b=l-2;n=l b/3;a=-3/b;\npp=Expand[(t+a-1)^(n-1)(t+a)^3];pv=CoefficientList[pp,t];qv=Drop[pv,2]/b^2;qq=FromDigits[Reverse[qv],t];\nacc=ConstantArray[0,n+2];Do[acc[[m+1]]=(qv[[m+1]]-(m+1)acc[[m+2]])/n,{m,n,0,-1}];back=FromDigits[Reverse[Most[acc]],t];\nexplicit=FromDigits[Reverse[Table[Sum[(-1)^j Factorial[m+j]/Factorial[m] qv[[m+j+1]]/n^(j+1),{j,0,n-m}],{m,0,n}]],t];\npa=pv[[1]];c=pa/b^2;bal=Expand[D[back,t]+n back-qq];prim=Together[n(back-c/t)+D[back-c/t,t]-pp/(b^2 t^2)];\nwrongInv=FromDigits[Reverse[Table[Sum[Factorial[m+j]/Factorial[m] qv[[m+j+1]]/n^(j+1),{j,0,n-m}],{m,0,n}]],t];\nwrongPrim=Together[n(back+c/t)+D[back+c/t,t]-pp/(b^2 t^2)];\n<|\"ell\"->e,\"N\"->n,\"positive\"->{Table[pj[n,a,j],{j,0,n+2}]===pv,pv[[2]]+n pa===0,Expand[back-explicit]===0,bal===0,prim===0,Length[qv]===n+1,Together[((r-1)^(n-1)r^3/(b^2(r-a)^2))*((r-1)/r)-(r-1)^n/(b+3/r)^2]===0},\n\"negative\"->{pv[[2]]-n pa=!=0,pv[[2]]+(n/2)pa=!=0,Expand[D[wrongInv,t]+n wrongInv-qq]=!=0,wrongPrim=!=0},\n\"Omega1OverExpN\"->Together[(back-c/t)/.t->(1-a)]|>];\ncases=makeCase/@{2,3,4};\n{KeyTake[#,{\"ell\",\"N\"}]&/@cases, \"All finite coefficient inputs are supplied by pj; no CO or normalized UP assertion.\"}","aa=-3/bb;\nlogResidue=Together[nn+(nn-1)/(aa-1)+3/aa];\npositive=Join[Flatten[Lookup[cases,\"positive\"]],{Together[logResidue-(3nn-bb(bb+2))/(bb+3)]===0,Together[logResidue/.nn->bb(bb+2)/3]===0,cases[[1]][\"Omega1OverExpN\"]===-135/16777216}];\nnegative=Flatten[Lookup[cases,\"negative\"]];\n{And@@positive,And@@negative,Length[positive],Length[negative],cases[[1]][\"Omega1OverExpN\"]}","summary=<|\"allPassed\"->(And@@positive&&And@@negative),\"positiveChecks\"->Length[positive],\"negativeControls\"->Length[negative],\"ells\"->{2,3,4},\"indices\"->Lookup[cases,\"N\"],\"ell2Omega1OverExp8\"->ToString[cases[[1]][\"Omega1OverExpN\"],InputForm],\"actualCOStatus\"->\"OPEN: general Omega(1) nonzero and normalized UP identification are not proved by this Notebook\"|>;If[!TrueQ[summary[\"allPassed\"]],Exit[7]];summary"};
outputs=Table[ToExpression[cells[[j]],InputForm],{j,Length[cells]}];
nb=Notebook[Join[{Cell["General integer-ell AS elementary primitive","Title"],Cell["Exact finite formulas, independent coefficient back-substitution and planted corruptions. Lean proves the general actual CH quadrature; this Notebook does not identify normalized UP or general CO.","Text"]},Flatten[Table[{Cell[BoxData[ToExpression["("<>cells[[j]]<>")",InputForm,Function[e,MakeBoxes[e,StandardForm],HoldAllComplete]]],"Input"],Cell[BoxData[ToBoxes[outputs[[j]],StandardForm]],"Output"]},{j,Length[cells]}],1]],WindowTitle->"General AS primitive exact controls"];
Put[nb,"/tmp/general_as_primitive_controls.nb"];
Export["/tmp/general_as_primitive_notebook_results.json",Join[summary,<|"inputCells"->Length[cells],"kernelVersion"->$VersionNumber,"positive"->positive,"negative"->negative|>],"RawJSON"];
Print[summary];Exit[0];
END_GENERAL_AS_NOTEBOOK_BUILDER

BEGIN_GENERAL_AS_SERIALIZED_NOTEBOOK
Notebook[{Cell["General integer-ell AS elementary primitive", "Title"], 
  Cell["Exact finite formulas, independent coefficient back-substitution and \
planted corruptions. Lean proves the general actual CH quadrature; this \
Notebook does not identify normalized UP or general CO.", "Text"], 
  Cell[BoxData[RowBox[{RowBox[{"ClearAll", "[", 
        RowBox[{"ell", ",", "ll", ",", "bb", ",", "nn", ",", "aa", ",", "t", 
          ",", "r", ",", "pj", ",", "makeCase"}], "]"}], ";", 
      RowBox[{RowBox[{"pj", "[", RowBox[{"n_", ",", "a_", ",", "j_"}], "]"}], 
        ":=", RowBox[{UnderoverscriptBox["\[Sum]", RowBox[{"k", "=", "0"}], 
           "3"], RowBox[{"If", "[", RowBox[{RowBox[{"0", "\[LessEqual]", 
                RowBox[{"j", "-", "k"}], "\[LessEqual]", RowBox[{"n", "-", 
                  "1"}]}], ",", RowBox[{RowBox[{"Binomial", "[", 
                  RowBox[{"3", ",", "k"}], "]"}], " ", SuperscriptBox["a", 
                 RowBox[{"3", "-", "k"}]], " ", RowBox[{"Binomial", "[", 
                  RowBox[{RowBox[{"n", "-", "1"}], ",", RowBox[{"j", "-", 
                      "k"}]}], "]"}], " ", SuperscriptBox[RowBox[
                  {"(", RowBox[{"a", "-", "1"}], ")"}], RowBox[{"n", "-", 
                   "1", "-", "j", "+", "k"}]]}], ",", "0"}], "]"}]}]}], ";", 
      RowBox[{RowBox[{"makeCase", "[", "e_", "]"}], ":=", 
        RowBox[{"Module", "[", RowBox[{RowBox[{"{", RowBox[{"l", ",", "b", 
                ",", "n", ",", "a", ",", "pp", ",", "pv", ",", "qv", ",", 
                "qq", ",", "acc", ",", "back", ",", "explicit", ",", "co", 
                ",", "pa", ",", "c", ",", "bal", ",", "prim", ",", 
                "wrongInv", ",", "wrongPrim"}], "}"}], ",", 
            RowBox[{RowBox[{"l", "=", RowBox[{"e", " ", RowBox[{"(", 
                    RowBox[{"e", "+", "1"}], ")"}]}]}], ";", RowBox[{"b", 
                "=", RowBox[{"l", "-", "2"}]}], ";", RowBox[{"n", "=", 
                FractionBox[RowBox[{"l", " ", "b"}], "3"]}], ";", 
              RowBox[{"a", "=", RowBox[{"-", FractionBox["3", "b"]}]}], ";", 
              RowBox[{"pp", "=", RowBox[{"Expand", "[", RowBox[
                   {SuperscriptBox[RowBox[{"(", RowBox[{"t", "+", "a", "-", 
                         "1"}], ")"}], RowBox[{"n", "-", "1"}]], " ", 
                    SuperscriptBox[RowBox[{"(", RowBox[{"t", "+", "a"}], 
                       ")"}], "3"]}], "]"}]}], ";", RowBox[{"pv", "=", 
                RowBox[{"CoefficientList", "[", RowBox[{"pp", ",", "t"}], 
                  "]"}]}], ";", RowBox[{"qv", "=", FractionBox[RowBox[
                  {"Drop", "[", RowBox[{"pv", ",", "2"}], "]"}], 
                 SuperscriptBox["b", "2"]]}], ";", RowBox[{"qq", "=", 
                RowBox[{"FromDigits", "[", RowBox[{RowBox[{"Reverse", "[", 
                      "qv", "]"}], ",", "t"}], "]"}]}], ";", RowBox[{"acc", 
                "=", RowBox[{"ConstantArray", "[", RowBox[{"0", ",", 
                    RowBox[{"n", "+", "2"}]}], "]"}]}], ";", RowBox[{"Do", 
                "[", RowBox[{RowBox[{RowBox[{"acc", "\[LeftDoubleBracket]", 
                      RowBox[{"m", "+", "1"}], "\[RightDoubleBracket]"}], 
                    "=", FractionBox[RowBox[{RowBox[{"qv", 
                         "\[LeftDoubleBracket]", RowBox[{"m", "+", "1"}], 
                         "\[RightDoubleBracket]"}], "-", RowBox[{RowBox[
                          {"(", RowBox[{"m", "+", "1"}], ")"}], " ", RowBox[
                          {"acc", "\[LeftDoubleBracket]", RowBox[{"m", "+", 
                          "2"}], "\[RightDoubleBracket]"}]}]}], "n"]}], ",", 
                  RowBox[{"{", RowBox[{"m", ",", "n", ",", "0", ",", 
                      RowBox[{"-", "1"}]}], "}"}]}], "]"}], ";", 
              RowBox[{"back", "=", RowBox[{"FromDigits", "[", RowBox[
                   {RowBox[{"Reverse", "[", RowBox[{"Most", "[", "acc", 
                        "]"}], "]"}], ",", "t"}], "]"}]}], ";", 
              RowBox[{"explicit", "=", RowBox[{"FromDigits", "[", 
                  RowBox[{RowBox[{"Reverse", "[", RowBox[{"Table", "[", 
                        RowBox[{RowBox[{UnderoverscriptBox["\[Sum]", RowBox[
                          {"j", "=", "0"}], RowBox[{"n", "-", "m"}]], 
                          FractionBox[RowBox[{SuperscriptBox[RowBox[{"(", 
                          RowBox[{"-", "1"}], ")"}], "j"], " ", RowBox[
                          {RowBox[{"(", RowBox[{"m", "+", "j"}], ")"}], 
                          "!"}], " ", RowBox[{"qv", "\[LeftDoubleBracket]", 
                          RowBox[{"m", "+", "j", "+", "1"}], 
                          "\[RightDoubleBracket]"}]}], RowBox[{RowBox[{"m", 
                          "!"}], " ", SuperscriptBox["n", RowBox[{"j", "+", 
                          "1"}]]}]]}], ",", RowBox[{"{", RowBox[{"m", ",", 
                          "0", ",", "n"}], "}"}]}], "]"}], "]"}], ",", "t"}], 
                  "]"}]}], ";", RowBox[{"pa", "=", RowBox[{"pv", 
                  "\[LeftDoubleBracket]", "1", "\[RightDoubleBracket]"}]}], 
              ";", RowBox[{"c", "=", FractionBox["pa", SuperscriptBox["b", 
                  "2"]]}], ";", RowBox[{"bal", "=", RowBox[{"Expand", "[", 
                  RowBox[{RowBox[{SubscriptBox["\[PartialD]", RowBox[{"t"}]], 
                      "back"}], "+", RowBox[{"n", " ", "back"}], "-", "qq"}], 
                  "]"}]}], ";", RowBox[{"prim", "=", RowBox[{"Together", "[", 
                  RowBox[{RowBox[{"n", " ", RowBox[{"(", RowBox[{"back", "-", 
                          FractionBox["c", "t"]}], ")"}]}], "+", RowBox[
                     {SubscriptBox["\[PartialD]", RowBox[{"t"}]], RowBox[
                       {"(", RowBox[{"back", "-", FractionBox["c", "t"]}], 
                        ")"}]}], "-", FractionBox["pp", RowBox[
                      {SuperscriptBox["b", "2"], " ", SuperscriptBox["t", 
                        "2"]}]]}], "]"}]}], ";", RowBox[{"wrongInv", "=", 
                RowBox[{"FromDigits", "[", RowBox[{RowBox[{"Reverse", "[", 
                      RowBox[{"Table", "[", RowBox[{RowBox[
                          {UnderoverscriptBox["\[Sum]", RowBox[{"j", "=", 
                          "0"}], RowBox[{"n", "-", "m"}]], FractionBox[
                          RowBox[{RowBox[{RowBox[{"(", RowBox[{"m", "+", 
                          "j"}], ")"}], "!"}], " ", RowBox[{"qv", 
                          "\[LeftDoubleBracket]", RowBox[{"m", "+", "j", "+", 
                          "1"}], "\[RightDoubleBracket]"}]}], RowBox[
                          {RowBox[{"m", "!"}], " ", SuperscriptBox["n", 
                          RowBox[{"j", "+", "1"}]]}]]}], ",", RowBox[{"{", 
                          RowBox[{"m", ",", "0", ",", "n"}], "}"}]}], "]"}], 
                      "]"}], ",", "t"}], "]"}]}], ";", RowBox[{"wrongPrim", 
                "=", RowBox[{"Together", "[", RowBox[{RowBox[{"n", " ", 
                      RowBox[{"(", RowBox[{"back", "+", FractionBox["c", 
                          "t"]}], ")"}]}], "+", RowBox[{SubscriptBox[
                       "\[PartialD]", RowBox[{"t"}]], RowBox[{"(", RowBox[
                         {"back", "+", FractionBox["c", "t"]}], ")"}]}], "-", 
                    FractionBox["pp", RowBox[{SuperscriptBox["b", "2"], " ", 
                       SuperscriptBox["t", "2"]}]]}], "]"}]}], ";", 
              RowBox[{"Association", "[", RowBox[{RowBox[{"\"ell\"", 
                    "\[Rule]", "e"}], ",", RowBox[{"\"N\"", "\[Rule]", "n"}], 
                  ",", RowBox[{"\"positive\"", "\[Rule]", RowBox[{"{", 
                      RowBox[{RowBox[{RowBox[{"Table", "[", RowBox[{RowBox[
                          {"pj", "[", RowBox[{"n", ",", "a", ",", "j"}], 
                          "]"}], ",", RowBox[{"{", RowBox[{"j", ",", "0", 
                          ",", RowBox[{"n", "+", "2"}]}], "}"}]}], "]"}], 
                          "===", "pv"}], ",", RowBox[{RowBox[{RowBox[{"pv", 
                          "\[LeftDoubleBracket]", "2", 
                          "\[RightDoubleBracket]"}], "+", RowBox[{"n", " ", 
                          "pa"}]}], "===", "0"}], ",", RowBox[{RowBox[
                          {"Expand", "[", RowBox[{"back", "-", "explicit"}], 
                          "]"}], "===", "0"}], ",", RowBox[{"bal", "===", 
                          "0"}], ",", RowBox[{"prim", "===", "0"}], ",", 
                        RowBox[{RowBox[{"Length", "[", "qv", "]"}], "===", 
                          RowBox[{"n", "+", "1"}]}], ",", RowBox[{RowBox[
                          {"Together", "[", RowBox[{FractionBox[RowBox[
                          {RowBox[{"(", RowBox[{SuperscriptBox[RowBox[{"(", 
                          RowBox[{"r", "-", "1"}], ")"}], RowBox[{"n", "-", 
                          "1"}]], " ", SuperscriptBox["r", "3"]}], ")"}], 
                          " ", RowBox[{"(", RowBox[{"r", "-", "1"}], ")"}]}], 
                          RowBox[{RowBox[{"(", RowBox[{SuperscriptBox["b", 
                          "2"], " ", SuperscriptBox[RowBox[{"(", RowBox[{"r", 
                          "-", "a"}], ")"}], "2"]}], ")"}], " ", "r"}]], "-", 
                          FractionBox[SuperscriptBox[RowBox[{"(", RowBox[
                          {"r", "-", "1"}], ")"}], "n"], SuperscriptBox[
                          RowBox[{"(", RowBox[{"b", "+", FractionBox["3", 
                          "r"]}], ")"}], "2"]]}], "]"}], "===", "0"}]}], 
                      "}"}]}], ",", RowBox[{"\"negative\"", "\[Rule]", 
                    RowBox[{"{", RowBox[{RowBox[{RowBox[{RowBox[{"pv", 
                          "\[LeftDoubleBracket]", "2", 
                          "\[RightDoubleBracket]"}], "-", RowBox[{"n", " ", 
                          "pa"}]}], "=!=", "0"}], ",", RowBox[{RowBox[
                          {RowBox[{"pv", "\[LeftDoubleBracket]", "2", 
                          "\[RightDoubleBracket]"}], "+", FractionBox[RowBox[
                          {"n", " ", "pa"}], "2"]}], "=!=", "0"}], ",", 
                        RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[
                          {SubscriptBox["\[PartialD]", RowBox[{"t"}]], 
                          "wrongInv"}], "+", RowBox[{"n", " ", "wrongInv"}], 
                          "-", "qq"}], "]"}], "=!=", "0"}], ",", RowBox[
                         {"wrongPrim", "=!=", "0"}]}], "}"}]}], ",", 
                  RowBox[{"\"Omega1OverExpN\"", "\[Rule]", RowBox[
                     {"Together", "[", RowBox[{RowBox[{"back", "-", 
                          FractionBox["c", "t"]}], "/.", "\[VeryThinSpace]", 
                        RowBox[{"t", "\[Rule]", RowBox[{"1", "-", "a"}]}]}], 
                      "]"}]}]}], "]"}]}]}], "]"}]}], ";", 
      RowBox[{"cases", "=", RowBox[{"makeCase", "/@", 
          RowBox[{"{", RowBox[{"2", ",", "3", ",", "4"}], "}"}]}]}], ";", 
      RowBox[{"{", RowBox[{RowBox[{RowBox[{"(", RowBox[{RowBox[{"KeyTake", 
                  "[", RowBox[{"#1", ",", RowBox[{"{", RowBox[{"\"ell\"", 
                        ",", "\"N\""}], "}"}]}], "]"}], "&"}], ")"}], "/@", 
            "cases"}], ",", "\"All finite coefficient inputs are supplied by \
pj; no CO or normalized UP assertion.\""}], "}"}]}]], "Input"], 
  Cell[BoxData[RowBox[
     {"{", RowBox[{RowBox[{"{", RowBox[{RowBox[{"\[LeftAssociation]", 
              RowBox[{RowBox[{"\"ell\"", "\[Rule]", "2"}], ",", 
                RowBox[{"\"N\"", "\[Rule]", "8"}]}], "\[RightAssociation]"}], 
            ",", RowBox[{"\[LeftAssociation]", RowBox[{RowBox[{"\"ell\"", 
                  "\[Rule]", "3"}], ",", RowBox[{"\"N\"", "\[Rule]", 
                  "40"}]}], "\[RightAssociation]"}], ",", 
            RowBox[{"\[LeftAssociation]", RowBox[{RowBox[{"\"ell\"", 
                  "\[Rule]", "4"}], ",", RowBox[{"\"N\"", "\[Rule]", 
                  "120"}]}], "\[RightAssociation]"}]}], "}"}], ",", "\"All \
finite coefficient inputs are supplied by pj; no CO or normalized UP \
assertion.\""}], "}"}]], "Output"], 
  Cell[BoxData[RowBox[
     {RowBox[{"aa", "=", RowBox[{"-", FractionBox["3", "bb"]}]}], ";", 
      RowBox[{"logResidue", "=", RowBox[{"Together", "[", 
          RowBox[{"nn", "+", FractionBox[RowBox[{"nn", "-", "1"}], 
             RowBox[{"aa", "-", "1"}]], "+", FractionBox["3", "aa"]}], 
          "]"}]}], ";", RowBox[{"positive", "=", 
        RowBox[{"Join", "[", RowBox[{RowBox[{"Flatten", "[", 
              RowBox[{"Lookup", "[", RowBox[{"cases", ",", "\"positive\""}], 
                "]"}], "]"}], ",", RowBox[{"{", RowBox[{RowBox[
                 {RowBox[{"Together", "[", RowBox[{"logResidue", "-", 
                      FractionBox[RowBox[{RowBox[{"3", " ", "nn"}], "-", 
                         RowBox[{"bb", " ", RowBox[{"(", RowBox[{"bb", "+", 
                          "2"}], ")"}]}]}], RowBox[{"bb", "+", "3"}]]}], 
                    "]"}], "===", "0"}], ",", RowBox[{RowBox[{"Together", 
                    "[", RowBox[{"logResidue", "/.", "\[VeryThinSpace]", 
                      RowBox[{"nn", "\[Rule]", RowBox[{FractionBox["1", "3"], 
                          " ", "bb", " ", RowBox[{"(", RowBox[{"bb", "+", 
                          "2"}], ")"}]}]}]}], "]"}], "===", "0"}], ",", 
                RowBox[{RowBox[{RowBox[{"cases", "\[LeftDoubleBracket]", "1", 
                      "\[RightDoubleBracket]"}], "[", "\"Omega1OverExpN\"", 
                    "]"}], "===", RowBox[{"-", FractionBox["135", 
                     "16777216"]}]}]}], "}"}]}], "]"}]}], ";", 
      RowBox[{"negative", "=", RowBox[{"Flatten", "[", 
          RowBox[{"Lookup", "[", RowBox[{"cases", ",", "\"negative\""}], 
            "]"}], "]"}]}], ";", 
      RowBox[{"{", RowBox[{RowBox[{"And", "@@", "positive"}], ",", 
          RowBox[{"And", "@@", "negative"}], ",", 
          RowBox[{"Length", "[", "positive", "]"}], ",", 
          RowBox[{"Length", "[", "negative", "]"}], ",", 
          RowBox[{RowBox[{"cases", "\[LeftDoubleBracket]", "1", 
              "\[RightDoubleBracket]"}], "[", "\"Omega1OverExpN\"", "]"}]}], 
        "}"}]}]], "Input"], 
  Cell[BoxData[RowBox[{"{", RowBox[{"True", ",", "True", ",", "24", ",", 
        "12", ",", RowBox[{"-", FractionBox["135", "16777216"]}]}], "}"}]], 
   "Output"], 
  Cell[BoxData[RowBox[{RowBox[{"summary", "=", 
        RowBox[{"Association", "[", RowBox[{RowBox[{"\"allPassed\"", 
              "\[Rule]", RowBox[{RowBox[{"And", "@@", "positive"}], "&&", 
                RowBox[{"And", "@@", "negative"}]}]}], ",", 
            RowBox[{"\"positiveChecks\"", "\[Rule]", RowBox[{"Length", "[", 
                "positive", "]"}]}], ",", RowBox[{"\"negativeControls\"", 
              "\[Rule]", RowBox[{"Length", "[", "negative", "]"}]}], ",", 
            RowBox[{"\"ells\"", "\[Rule]", RowBox[{"{", RowBox[{"2", ",", 
                  "3", ",", "4"}], "}"}]}], ",", RowBox[{"\"indices\"", 
              "\[Rule]", RowBox[{"Lookup", "[", RowBox[{"cases", ",", 
                  "\"N\""}], "]"}]}], ",", RowBox[{"\"ell2Omega1OverExp8\"", 
              "\[Rule]", RowBox[{"ToString", "[", RowBox[
                 {RowBox[{RowBox[{"cases", "\[LeftDoubleBracket]", "1", 
                      "\[RightDoubleBracket]"}], "[", "\"Omega1OverExpN\"", 
                    "]"}], ",", "InputForm"}], "]"}]}], ",", 
            RowBox[{"\"actualCOStatus\"", "\[Rule]", "\"OPEN: general \
Omega(1) nonzero and normalized UP identification are not proved by this \
Notebook\""}]}], "]"}]}], ";", RowBox[{"If", "[", 
        RowBox[{RowBox[{"!", RowBox[{"TrueQ", "[", RowBox[{"summary", "[", 
                "\"allPassed\"", "]"}], "]"}]}], ",", 
          RowBox[{"Exit", "[", "7", "]"}]}], "]"}], ";", "summary"}]], 
   "Input"], Cell[BoxData[RowBox[{"\[LeftAssociation]", 
      RowBox[{RowBox[{"\"allPassed\"", "\[Rule]", "True"}], ",", 
        RowBox[{"\"positiveChecks\"", "\[Rule]", "24"}], ",", 
        RowBox[{"\"negativeControls\"", "\[Rule]", "12"}], ",", 
        RowBox[{"\"ells\"", "\[Rule]", RowBox[
           {"{", RowBox[{"2", ",", "3", ",", "4"}], "}"}]}], ",", 
        RowBox[{"\"indices\"", "\[Rule]", RowBox[
           {"{", RowBox[{"8", ",", "40", ",", "120"}], "}"}]}], ",", 
        RowBox[{"\"ell2Omega1OverExp8\"", "\[Rule]", "\"-135/16777216\""}], 
        ",", RowBox[{"\"actualCOStatus\"", "\[Rule]", "\"OPEN: general \
Omega(1) nonzero and normalized UP identification are not proved by this \
Notebook\""}]}], "\[RightAssociation]"}]], "Output"]}, 
 WindowTitle -> "General AS primitive exact controls"]

END_GENERAL_AS_SERIALIZED_NOTEBOOK
-/
