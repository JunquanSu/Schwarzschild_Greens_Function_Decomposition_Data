import RWZ.GeneralASOutgoingControls

/-!
Self-contained exact Mathematica Notebook and builder. Every finite K/B
coefficient and index is explicit. Fresh-kernel replay evaluates the saved
input boxes. CAS controls do not replace the all-integer native proof of
negative Omega(1) or the actual two-row bank uniqueness theorem.

BEGIN_GENERAL_AS_OUTGOING_NOTEBOOK_BUILDER
cells={"ClearAll[t,s,u,v,r,makeCase];\nmakeCase[ell_]:=Module[{l,b,n,a,c,de,d,al,be,eco,kco,ee,kk,rr,ss,pv,qv,acc,back,original,co},\nl=ell(ell+1);b=l-2;n=l b/3;a=-3/b;c=(b+3)/b;de=3/(b^2(b+3));d=-3 Factorial[n-1]/(n^n b^2(b+3));al=((2-c)/b^2-de)/n;be=1/(n b^2);\neco[j_]:=If[0<=j<n,(-n)^j/Factorial[j],0];\nkco[j_]:=d(c eco[j]+eco[j-1])+If[j==n,al,0]+If[j==n+1,be,0];\nee=Sum[eco[j]t^j,{j,0,n-1}];kk=Expand[d(t+c)ee+al t^n+be t^(n+1)];\nrr=n b^2(1-u)Sum[kco[n+1-j]v^j,{j,0,n+1}];ss=Expand[(u^3-u^2)D[rr,u]-u v D[rr,v]];\npv=CoefficientList[Expand[(s+a-1)^(n-1)(s+a)^3],s];qv=Drop[pv,2]/b^2;acc=ConstantArray[0,n+2];Do[acc[[m+1]]=(qv[[m+1]]-(m+1)acc[[m+2]])/n,{m,n,0,-1}];back=FromDigits[Reverse[Most[acc]],s];original=Expand[s back-pv[[1]]/b^2];co=-n^n b^2(l+1)/(3 Factorial[n-1] Exp[n]);\n<|\"ell\"->ell,\"N\"->n,\"positive\"->{EvenQ[n],Table[kco[j],{j,0,n+1}]===CoefficientList[kk,t],Expand[(t+c)D[kk,t]+(n(t+c)-1)kk-t^(n-1)(t+1)^3/b^2]===0,Expand[(kk/.t->s-c)-original]===0,Together[d-de/(n eco[n-1])]===0,Together[(kk/.t->0)/c-d]===0,Together[n b^2 Coefficient[kk,t,n+1]-1]===0,(rr/.{u->0,v->0})===1,(ss/.{u->0,v->0})===0,FullSimplify[co Exp[n]d]===1,d<0},\"negative\"->{d>0===False,Together[(-3 Factorial[n]/(n^n b^2(l+1)))-d]=!=0,(2rr/.{u->0,v->0})=!=1,pv[[2]]+(n/2)pv[[1]]=!=0}|>];\ncases=makeCase/@{2,3,4};KeyTake[#,{\"ell\",\"N\"}]&/@cases","ClearAll[bb,nn];cc=(bb+3)/bb;delta=3/(bb^2(bb+3));alpha=((2-cc)/bb^2-delta)/nn;beta=1/(nn bb^2);\nrowResidual=Factor[Together[2cc delta+(nn-1+nn cc)alpha+cc(nn+1)beta-3/bb^2]];\npositive=Join[Flatten[Lookup[cases,\"positive\"]],{Together[rowResidual-9(bb(bb+2)-3nn)/(bb^4(bb+3)nn)]===0,Together[rowResidual/.nn->bb(bb+2)/3]===0,Together[delta cc^2+nn cc alpha-1/bb^2]===0,Limit[(Exp[r]+Exp[-r])/Exp[r],r->Infinity]===1,Limit[(Exp[r]-Exp[-r])/Exp[r],r->Infinity]===1}];\nnegative=Join[Flatten[Lookup[cases,\"negative\"]],{(1*0-1*2)=!=0,Re[-1]>=0===False}];\n{And@@positive,And@@negative,Length[positive],Length[negative],rowResidual}","summary=<|\"allPassed\"->(And@@positive&&And@@negative),\"positiveChecks\"->Length[positive],\"negativeControls\"->Length[negative],\"ells\"->{2,3,4},\"indices\"->Lookup[cases,\"N\"],\"status\"->\"General Omega(1) negative and actual two-bank normalized UP/CO are Lean theorems; finite CAS examples are independent controls, not an all-ell inference.\"|>;If[!TrueQ[summary[\"allPassed\"]],Exit[7]];summary"};
outputs=Table[ToExpression[cells[[j]],InputForm],{j,Length[cells]}];
nb=Notebook[Join[{Cell["General integer-ell AS outgoing / exact CO","Title"],Cell["Finite inputs eco/kco specify every coefficient and range. Independent original-primitive coefficient back-substitution is compared with a new truncated-exponential construction. Native Lean identifies actual two-row vertical banks; growing-real-infinity unit rows alone are deliberately shown nonunique.","Text"]},Flatten[Table[{Cell[BoxData[ToExpression["("<>cells[[j]]<>")",InputForm,Function[e,MakeBoxes[e,StandardForm],HoldAllComplete]]],"Input"],Cell[BoxData[ToBoxes[outputs[[j]],StandardForm]],"Output"]},{j,Length[cells]}],1]],WindowTitle->"General AS outgoing exact controls"];
Put[nb,"/tmp/general_as_outgoing_controls.nb"];
Export["/tmp/general_as_outgoing_notebook_results.json",Join[summary,<|"inputCells"->Length[cells],"kernelVersion"->$VersionNumber,"positive"->positive,"negative"->negative|>],"RawJSON"];Print[summary];Exit[0];
END_GENERAL_AS_OUTGOING_NOTEBOOK_BUILDER

BEGIN_GENERAL_AS_OUTGOING_SERIALIZED_NOTEBOOK
Notebook[{Cell["General integer-ell AS outgoing / exact CO", "Title"], 
  Cell["Finite inputs eco/kco specify every coefficient and range. \
Independent original-primitive coefficient back-substitution is compared with \
a new truncated-exponential construction. Native Lean identifies actual \
two-row vertical banks; growing-real-infinity unit rows alone are \
deliberately shown nonunique.", "Text"], 
  Cell[BoxData[RowBox[{RowBox[{"ClearAll", "[", 
        RowBox[{"t", ",", "s", ",", "u", ",", "v", ",", "r", ",", 
          "makeCase"}], "]"}], ";", 
      RowBox[{RowBox[{"makeCase", "[", "ell_", "]"}], ":=", 
        RowBox[{"Module", "[", RowBox[{RowBox[{"{", RowBox[{"l", ",", "b", 
                ",", "n", ",", "a", ",", "c", ",", "de", ",", "d", ",", "al", 
                ",", "be", ",", "eco", ",", "kco", ",", "ee", ",", "kk", ",", 
                "rr", ",", "ss", ",", "pv", ",", "qv", ",", "acc", ",", 
                "back", ",", "original", ",", "co"}], "}"}], ",", 
            RowBox[{RowBox[{"l", "=", RowBox[{"ell", " ", RowBox[
                   {"(", RowBox[{"ell", "+", "1"}], ")"}]}]}], ";", 
              RowBox[{"b", "=", RowBox[{"l", "-", "2"}]}], ";", 
              RowBox[{"n", "=", FractionBox[RowBox[{"l", " ", "b"}], "3"]}], 
              ";", RowBox[{"a", "=", RowBox[{"-", FractionBox["3", "b"]}]}], 
              ";", RowBox[{"c", "=", FractionBox[RowBox[{"b", "+", "3"}], 
                 "b"]}], ";", RowBox[{"de", "=", FractionBox["3", 
                 RowBox[{SuperscriptBox["b", "2"], " ", RowBox[{"(", 
                     RowBox[{"b", "+", "3"}], ")"}]}]]}], ";", 
              RowBox[{"d", "=", RowBox[{"-", FractionBox[RowBox[{"3", " ", 
                     RowBox[{RowBox[{"(", RowBox[{"n", "-", "1"}], ")"}], 
                       "!"}]}], RowBox[{SuperscriptBox["n", "n"], " ", 
                     SuperscriptBox["b", "2"], " ", RowBox[{"(", RowBox[
                        {"b", "+", "3"}], ")"}]}]]}]}], ";", RowBox[{"al", 
                "=", FractionBox[RowBox[{FractionBox[RowBox[{"2", "-", "c"}], 
                    SuperscriptBox["b", "2"]], "-", "de"}], "n"]}], ";", 
              RowBox[{"be", "=", FractionBox["1", RowBox[{"n", " ", 
                   SuperscriptBox["b", "2"]}]]}], ";", RowBox[{
                RowBox[{"eco", "[", "j_", "]"}], ":=", RowBox[{"If", "[", 
                  RowBox[{RowBox[{"0", "\[LessEqual]", "j", "<", "n"}], ",", 
                    FractionBox[SuperscriptBox[RowBox[{"(", RowBox[{"-", 
                          "n"}], ")"}], "j"], RowBox[{"j", "!"}]], ",", 
                    "0"}], "]"}]}], ";", RowBox[{RowBox[{"kco", "[", "j_", 
                  "]"}], ":=", RowBox[{RowBox[{"d", " ", RowBox[{"(", 
                      RowBox[{RowBox[{"c", " ", RowBox[{"eco", "[", "j", 
                          "]"}]}], "+", RowBox[{"eco", "[", RowBox[{"j", "-", 
                          "1"}], "]"}]}], ")"}]}], "+", RowBox[{"If", "[", 
                    RowBox[{RowBox[{"j", "\[Equal]", "n"}], ",", "al", ",", 
                      "0"}], "]"}], "+", RowBox[{"If", "[", RowBox[
                     {RowBox[{"j", "\[Equal]", RowBox[{"n", "+", "1"}]}], 
                      ",", "be", ",", "0"}], "]"}]}]}], ";", RowBox[{"ee", 
                "=", RowBox[{UnderoverscriptBox["\[Sum]", RowBox[{"j", "=", 
                     "0"}], RowBox[{"n", "-", "1"}]], RowBox[
                   {RowBox[{"eco", "[", "j", "]"}], " ", SuperscriptBox["t", 
                     "j"]}]}]}], ";", RowBox[{"kk", "=", RowBox[{"Expand", 
                  "[", RowBox[{RowBox[{"d", " ", RowBox[{"(", RowBox[
                         {"t", "+", "c"}], ")"}], " ", "ee"}], "+", 
                    RowBox[{"al", " ", SuperscriptBox["t", "n"]}], "+", 
                    RowBox[{"be", " ", SuperscriptBox["t", RowBox[{"n", "+", 
                         "1"}]]}]}], "]"}]}], ";", RowBox[{"rr", "=", 
                RowBox[{"n", " ", SuperscriptBox["b", "2"], " ", 
                  RowBox[{"(", RowBox[{"1", "-", "u"}], ")"}], " ", 
                  RowBox[{UnderoverscriptBox["\[Sum]", RowBox[{"j", "=", 
                       "0"}], RowBox[{"n", "+", "1"}]], RowBox[
                     {RowBox[{"kco", "[", RowBox[{"n", "+", "1", "-", "j"}], 
                        "]"}], " ", SuperscriptBox["v", "j"]}]}]}]}], ";", 
              RowBox[{"ss", "=", RowBox[{"Expand", "[", RowBox[
                   {RowBox[{RowBox[{"(", RowBox[{SuperscriptBox["u", "3"], 
                          "-", SuperscriptBox["u", "2"]}], ")"}], " ", 
                      RowBox[{SubscriptBox["\[PartialD]", RowBox[{"u"}]], 
                        "rr"}]}], "-", RowBox[{"u", " ", "v", " ", RowBox[
                       {SubscriptBox["\[PartialD]", RowBox[{"v"}]], 
                        "rr"}]}]}], "]"}]}], ";", RowBox[{"pv", "=", 
                RowBox[{"CoefficientList", "[", RowBox[{RowBox[{"Expand", 
                      "[", RowBox[{SuperscriptBox[RowBox[{"(", RowBox[{"s", 
                          "+", "a", "-", "1"}], ")"}], RowBox[{"n", "-", 
                          "1"}]], " ", SuperscriptBox[RowBox[{"(", RowBox[
                          {"s", "+", "a"}], ")"}], "3"]}], "]"}], ",", "s"}], 
                  "]"}]}], ";", RowBox[{"qv", "=", FractionBox[RowBox[
                  {"Drop", "[", RowBox[{"pv", ",", "2"}], "]"}], 
                 SuperscriptBox["b", "2"]]}], ";", RowBox[{"acc", "=", 
                RowBox[{"ConstantArray", "[", RowBox[{"0", ",", RowBox[
                     {"n", "+", "2"}]}], "]"}]}], ";", RowBox[{"Do", "[", 
                RowBox[{RowBox[{RowBox[{"acc", "\[LeftDoubleBracket]", 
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
                        "]"}], "]"}], ",", "s"}], "]"}]}], ";", 
              RowBox[{"original", "=", RowBox[{"Expand", "[", RowBox[
                   {RowBox[{"s", " ", "back"}], "-", FractionBox[RowBox[
                      {"pv", "\[LeftDoubleBracket]", "1", 
                       "\[RightDoubleBracket]"}], SuperscriptBox["b", 
                      "2"]]}], "]"}]}], ";", RowBox[{"co", "=", 
                RowBox[{"-", FractionBox[RowBox[{SuperscriptBox["n", "n"], 
                     " ", SuperscriptBox["b", "2"], " ", RowBox[{"(", 
                       RowBox[{"l", "+", "1"}], ")"}]}], RowBox[{"3", " ", 
                     RowBox[{RowBox[{"(", RowBox[{"n", "-", "1"}], ")"}], 
                       "!"}], " ", RowBox[{"Exp", "[", "n", "]"}]}]]}]}], 
              ";", RowBox[{"Association", "[", RowBox[{RowBox[{"\"ell\"", 
                    "\[Rule]", "ell"}], ",", RowBox[{"\"N\"", "\[Rule]", 
                    "n"}], ",", RowBox[{"\"positive\"", "\[Rule]", 
                    RowBox[{"{", RowBox[{RowBox[{"EvenQ", "[", "n", "]"}], 
                        ",", RowBox[{RowBox[{"Table", "[", RowBox[{RowBox[
                          {"kco", "[", "j", "]"}], ",", RowBox[{"{", RowBox[
                          {"j", ",", "0", ",", RowBox[{"n", "+", "1"}]}], 
                          "}"}]}], "]"}], "===", RowBox[{"CoefficientList", 
                          "[", RowBox[{"kk", ",", "t"}], "]"}]}], ",", 
                        RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[
                          {RowBox[{"(", RowBox[{"t", "+", "c"}], ")"}], " ", 
                          RowBox[{SubscriptBox["\[PartialD]", RowBox[{"t"}]], 
                          "kk"}]}], "+", RowBox[{RowBox[{"(", RowBox[{RowBox[
                          {"n", " ", RowBox[{"(", RowBox[{"t", "+", "c"}], 
                          ")"}]}], "-", "1"}], ")"}], " ", "kk"}], "-", 
                          FractionBox[RowBox[{SuperscriptBox["t", RowBox[
                          {"n", "-", "1"}]], " ", SuperscriptBox[RowBox[
                          {"(", RowBox[{"t", "+", "1"}], ")"}], "3"]}], 
                          SuperscriptBox["b", "2"]]}], "]"}], "===", "0"}], 
                        ",", RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[
                          {"(", RowBox[{"kk", "/.", "\[VeryThinSpace]", 
                          RowBox[{"t", "\[Rule]", RowBox[{"s", "-", 
                          "c"}]}]}], ")"}], "-", "original"}], "]"}], "===", 
                          "0"}], ",", RowBox[{RowBox[{"Together", "[", 
                          RowBox[{"d", "-", FractionBox["de", RowBox[{"n", 
                          " ", RowBox[{"eco", "[", RowBox[{"n", "-", "1"}], 
                          "]"}]}]]}], "]"}], "===", "0"}], ",", RowBox[
                         {RowBox[{"Together", "[", RowBox[{FractionBox[RowBox[
                          {"kk", "/.", "\[VeryThinSpace]", RowBox[{"t", 
                          "\[Rule]", "0"}]}], "c"], "-", "d"}], "]"}], "===", 
                          "0"}], ",", RowBox[{RowBox[{"Together", "[", 
                          RowBox[{RowBox[{"n", " ", SuperscriptBox["b", "2"], 
                          " ", RowBox[{"Coefficient", "[", RowBox[{"kk", ",", 
                          "t", ",", RowBox[{"n", "+", "1"}]}], "]"}]}], "-", 
                          "1"}], "]"}], "===", "0"}], ",", RowBox[
                         {RowBox[{"(", RowBox[{"rr", "/.", 
                          "\[VeryThinSpace]", RowBox[{"{", RowBox[{RowBox[
                          {"u", "\[Rule]", "0"}], ",", RowBox[{"v", 
                          "\[Rule]", "0"}]}], "}"}]}], ")"}], "===", "1"}], 
                        ",", RowBox[{RowBox[{"(", RowBox[{"ss", "/.", 
                          "\[VeryThinSpace]", RowBox[{"{", RowBox[{RowBox[
                          {"u", "\[Rule]", "0"}], ",", RowBox[{"v", 
                          "\[Rule]", "0"}]}], "}"}]}], ")"}], "===", "0"}], 
                        ",", RowBox[{RowBox[{"FullSimplify", "[", RowBox[
                          {"co", " ", RowBox[{"Exp", "[", "n", "]"}], " ", 
                          "d"}], "]"}], "===", "1"}], ",", RowBox[{"d", "<", 
                          "0"}]}], "}"}]}], ",", RowBox[{"\"negative\"", 
                    "\[Rule]", RowBox[{"{", RowBox[{RowBox[{RowBox[{"(", 
                          RowBox[{"d", ">", "0"}], ")"}], "===", "False"}], 
                        ",", RowBox[{RowBox[{"Together", "[", RowBox[
                          {RowBox[{"-", FractionBox[RowBox[{"3", " ", RowBox[
                          {"n", "!"}]}], RowBox[{SuperscriptBox["n", "n"], 
                          " ", SuperscriptBox["b", "2"], " ", RowBox[{"(", 
                          RowBox[{"l", "+", "1"}], ")"}]}]]}], "-", "d"}], 
                          "]"}], "=!=", "0"}], ",", RowBox[{RowBox[{"(", 
                          RowBox[{RowBox[{"2", " ", "rr"}], "/.", 
                          "\[VeryThinSpace]", RowBox[{"{", RowBox[{RowBox[
                          {"u", "\[Rule]", "0"}], ",", RowBox[{"v", 
                          "\[Rule]", "0"}]}], "}"}]}], ")"}], "=!=", "1"}], 
                        ",", RowBox[{RowBox[{RowBox[{"pv", 
                          "\[LeftDoubleBracket]", "2", 
                          "\[RightDoubleBracket]"}], "+", RowBox[{FractionBox[
                          "1", "2"], " ", "n", " ", RowBox[{"pv", 
                          "\[LeftDoubleBracket]", "1", 
                          "\[RightDoubleBracket]"}]}]}], "=!=", "0"}]}], 
                      "}"}]}]}], "]"}]}]}], "]"}]}], ";", 
      RowBox[{"cases", "=", RowBox[{"makeCase", "/@", 
          RowBox[{"{", RowBox[{"2", ",", "3", ",", "4"}], "}"}]}]}], ";", 
      RowBox[{RowBox[{"(", RowBox[{RowBox[{"KeyTake", "[", RowBox[{"#1", ",", 
                RowBox[{"{", RowBox[{"\"ell\"", ",", "\"N\""}], "}"}]}], 
              "]"}], "&"}], ")"}], "/@", "cases"}]}]], "Input"], 
  Cell[BoxData[RowBox[{"{", RowBox[{RowBox[{"\[LeftAssociation]", 
          RowBox[{RowBox[{"\"ell\"", "\[Rule]", "2"}], ",", 
            RowBox[{"\"N\"", "\[Rule]", "8"}]}], "\[RightAssociation]"}], 
        ",", RowBox[{"\[LeftAssociation]", RowBox[
           {RowBox[{"\"ell\"", "\[Rule]", "3"}], ",", 
            RowBox[{"\"N\"", "\[Rule]", "40"}]}], "\[RightAssociation]"}], 
        ",", RowBox[{"\[LeftAssociation]", RowBox[
           {RowBox[{"\"ell\"", "\[Rule]", "4"}], ",", 
            RowBox[{"\"N\"", "\[Rule]", "120"}]}], "\[RightAssociation]"}]}], 
      "}"}]], "Output"], 
  Cell[BoxData[RowBox[{RowBox[{"ClearAll", "[", RowBox[{"bb", ",", "nn"}], 
        "]"}], ";", RowBox[{"cc", "=", FractionBox[RowBox[{"bb", "+", "3"}], 
         "bb"]}], ";", RowBox[{"delta", "=", FractionBox["3", 
         RowBox[{SuperscriptBox["bb", "2"], " ", 
           RowBox[{"(", RowBox[{"bb", "+", "3"}], ")"}]}]]}], ";", 
      RowBox[{"alpha", "=", FractionBox[RowBox[
          {FractionBox[RowBox[{"2", "-", "cc"}], SuperscriptBox["bb", "2"]], 
           "-", "delta"}], "nn"]}], ";", 
      RowBox[{"beta", "=", FractionBox["1", RowBox[{"nn", " ", 
           SuperscriptBox["bb", "2"]}]]}], ";", 
      RowBox[{"rowResidual", "=", RowBox[{"Factor", "[", 
          RowBox[{"Together", "[", RowBox[{RowBox[{"2", " ", "cc", " ", 
                "delta"}], "+", RowBox[{RowBox[{"(", RowBox[{"nn", "-", "1", 
                    "+", RowBox[{"nn", " ", "cc"}]}], ")"}], " ", "alpha"}], 
              "+", RowBox[{"cc", " ", RowBox[{"(", RowBox[{"nn", "+", "1"}], 
                  ")"}], " ", "beta"}], "-", FractionBox["3", SuperscriptBox[
                "bb", "2"]]}], "]"}], "]"}]}], ";", 
      RowBox[{"positive", "=", RowBox[{"Join", "[", 
          RowBox[{RowBox[{"Flatten", "[", RowBox[{"Lookup", "[", 
                RowBox[{"cases", ",", "\"positive\""}], "]"}], "]"}], ",", 
            RowBox[{"{", RowBox[{RowBox[{RowBox[{"Together", "[", RowBox[
                     {"rowResidual", "-", FractionBox[RowBox[{"9", " ", 
                         RowBox[{"(", RowBox[{RowBox[{"bb", " ", RowBox[
                          {"(", RowBox[{"bb", "+", "2"}], ")"}]}], "-", 
                          RowBox[{"3", " ", "nn"}]}], ")"}]}], RowBox[
                        {SuperscriptBox["bb", "4"], " ", RowBox[{"(", RowBox[
                          {"bb", "+", "3"}], ")"}], " ", "nn"}]]}], "]"}], 
                  "===", "0"}], ",", RowBox[{RowBox[{"Together", "[", 
                    RowBox[{"rowResidual", "/.", "\[VeryThinSpace]", 
                      RowBox[{"nn", "\[Rule]", RowBox[{FractionBox["1", "3"], 
                          " ", "bb", " ", RowBox[{"(", RowBox[{"bb", "+", 
                          "2"}], ")"}]}]}]}], "]"}], "===", "0"}], ",", 
                RowBox[{RowBox[{"Together", "[", RowBox[{RowBox[{"delta", 
                        " ", SuperscriptBox["cc", "2"]}], "+", RowBox[
                       {"nn", " ", "cc", " ", "alpha"}], "-", FractionBox[
                       "1", SuperscriptBox["bb", "2"]]}], "]"}], "===", 
                  "0"}], ",", RowBox[{RowBox[{UnderscriptBox["\[Limit]", 
                     RowBox[{"r", "\[Rule]", "\[Infinity]"}]], FractionBox[
                     RowBox[{RowBox[{"Exp", "[", "r", "]"}], "+", RowBox[
                        {"Exp", "[", RowBox[{"-", "r"}], "]"}]}], RowBox[
                      {"Exp", "[", "r", "]"}]]}], "===", "1"}], ",", 
                RowBox[{RowBox[{UnderscriptBox["\[Limit]", RowBox[{"r", 
                       "\[Rule]", "\[Infinity]"}]], FractionBox[RowBox[
                      {RowBox[{"Exp", "[", "r", "]"}], "-", RowBox[{"Exp", 
                         "[", RowBox[{"-", "r"}], "]"}]}], RowBox[{"Exp", 
                       "[", "r", "]"}]]}], "===", "1"}]}], "}"}]}], "]"}]}], 
      ";", RowBox[{"negative", "=", RowBox[{"Join", "[", 
          RowBox[{RowBox[{"Flatten", "[", RowBox[{"Lookup", "[", 
                RowBox[{"cases", ",", "\"negative\""}], "]"}], "]"}], ",", 
            RowBox[{"{", RowBox[{RowBox[{RowBox[{RowBox[{"1", " ", "0"}], 
                    "-", RowBox[{"1", " ", "2"}]}], "=!=", "0"}], ",", 
                RowBox[{RowBox[{"(", RowBox[{RowBox[{"Re", "[", RowBox[
                         {"-", "1"}], "]"}], "\[GreaterEqual]", "0"}], ")"}], 
                  "===", "False"}]}], "}"}]}], "]"}]}], ";", 
      RowBox[{"{", RowBox[{RowBox[{"And", "@@", "positive"}], ",", 
          RowBox[{"And", "@@", "negative"}], ",", 
          RowBox[{"Length", "[", "positive", "]"}], ",", 
          RowBox[{"Length", "[", "negative", "]"}], ",", "rowResidual"}], 
        "}"}]}]], "Input"], 
  Cell[BoxData[RowBox[{"{", RowBox[{"True", ",", "True", ",", "38", ",", 
        "14", ",", FractionBox[RowBox[{"9", " ", 
           RowBox[{"(", RowBox[{RowBox[{"2", " ", "bb"}], "+", SuperscriptBox[
                "bb", "2"], "-", RowBox[{"3", " ", "nn"}]}], ")"}]}], 
         RowBox[{SuperscriptBox["bb", "4"], " ", 
           RowBox[{"(", RowBox[{"3", "+", "bb"}], ")"}], " ", "nn"}]]}], 
      "}"}]], "Output"], 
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
                  "\"N\""}], "]"}]}], ",", RowBox[{"\"status\"", "\[Rule]", "\
\"General Omega(1) negative and actual two-bank normalized UP/CO are Lean \
theorems; finite CAS examples are independent controls, not an all-ell \
inference.\""}]}], "]"}]}], ";", RowBox[{"If", "[", 
        RowBox[{RowBox[{"!", RowBox[{"TrueQ", "[", RowBox[{"summary", "[", 
                "\"allPassed\"", "]"}], "]"}]}], ",", 
          RowBox[{"Exit", "[", "7", "]"}]}], "]"}], ";", "summary"}]], 
   "Input"], Cell[BoxData[RowBox[{"\[LeftAssociation]", 
      RowBox[{RowBox[{"\"allPassed\"", "\[Rule]", "True"}], ",", 
        RowBox[{"\"positiveChecks\"", "\[Rule]", "38"}], ",", 
        RowBox[{"\"negativeControls\"", "\[Rule]", "14"}], ",", 
        RowBox[{"\"ells\"", "\[Rule]", RowBox[
           {"{", RowBox[{"2", ",", "3", ",", "4"}], "}"}]}], ",", 
        RowBox[{"\"indices\"", "\[Rule]", RowBox[
           {"{", RowBox[{"8", ",", "40", ",", "120"}], "}"}]}], ",", 
        RowBox[{"\"status\"", "\[Rule]", "\"General Omega(1) negative and \
actual two-bank normalized UP/CO are Lean theorems; finite CAS examples are \
independent controls, not an all-ell inference.\""}]}], 
      "\[RightAssociation]"}]], "Output"]}, 
 WindowTitle -> "General AS outgoing exact controls"]

END_GENERAL_AS_OUTGOING_SERIALIZED_NOTEBOOK
-/
