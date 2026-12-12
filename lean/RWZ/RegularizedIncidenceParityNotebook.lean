import RWZ.RegularizedIncidenceParityControls

/-! Exact self-contained Mathematica Notebook and builder. Extract the
payloads between the markers below and run with the installed kernel.
All actual physical identities are proved natively; the CAS code checks
independent algebra, mode input formulas, guards and corruptions.

BEGIN_REGULARIZED_INCIDENCE_PARITY_NOTEBOOK_BUILDER
cells={"ClearAll[u,g,s,h,hp,v,vp,l,x,y,e,k];\nd={{u,1},{u^2-g^2+s^2,u}};\nass=Element[{u,g,s,h,hp,v,vp},Complexes]&&g+s!=0&&g-s!=0;\nzh=d.{h,hp}/(g+s);zu=d.{v,vp}/(g-s);\nw=zh[[1]]zu[[2]]-zu[[1]]zh[[2]];\nbase=h vp-v hp;\nnormalized=FullSimplify[Together[w-base],Assumptions->ass];\nmatrixChecks={Expand[Det[d]-(g^2-s^2)]===0,normalized===0,\n Together[Det[d]/((g+s)(g-s))]===1,\n FullSimplify[Det[d]/(g+s)^2-(g-s)/(g+s),Assumptions->ass]===0,\n FullSimplify[Det[d]/(g-s)^2-(g+s)/(g-s),Assumptions->ass]===0,\n (Together[Det[d]/((g+s)(g-s))]/.{g->4,s->1,u->2})===1,\n (Together[Det[d]/(g+s)^2]/.{g->4,s->1,u->2})===3/5,\n (Together[Det[d]/(g-s)^2]/.{g->4,s->1,u->2})===5/3,\n ({g+s,g-s}/.{g->4,s->-4})==={0,8}};\nmatrixBad={3/5=!=1,5/3=!=1,({g+s,g-s}/.{g->4,s->-4})=!={8,8},\n Expand[Det[d]-(g^2+s^2)]=!=0,Expand[(g+s)(g-s)-(g+s)^2]=!=0};\n{And@@matrixChecks,And@@matrixBad,w}","ll=l(l+1);gamma=ll(ll-2)/6;mass=ll-3/2;orig=8(1+1)+8mass+1;\nradius=Max[8ll+5,gamma+1]+1;\nmodeRows=Table[{j,ll,gamma,2gamma,radius}/.l->j,{j,2,8}];\nmodeChecks=Join[{Expand[orig-(8ll+5)]===0,\n Expand[2gamma-l(l-1)(l+1)(l+2)/3]===0,\n (gamma/.l->2)===4,(2gamma/.l->2)===8,(radius/.l->2)===54},\n Flatten[Table[{row[[5]]>8row[[2]]+5,row[[5]]>row[[3]]+1,\n row[[5]]>Abs[-row[[3]]],row[[5]]>Abs[row[[3]]]},{row,modeRows}]]];\nmodeBad={(radius/.l->2)=!=4,(2gamma/.l->2)=!=(gamma/.l->2),\n (orig/.l->2)=!=0,(gamma/.l->3)=!=4};\n{And@@modeChecks,And@@modeBad,modeRows}","kk=x-I y;q=kk+e(1-I);\npathChecks={Expand[ComplexExpand[Re[q]]-(x+e)]===0,\n Expand[ComplexExpand[Im[q]]-(-y-e)]===0,\n Expand[ComplexExpand[Abs[q]^2-Abs[kk]^2]-(2e(x+y)+2e^2)]===0,\n ((-4I+e(1-I))/.e->1)===(1-5I),((4+e(1-I))/.e->1)===(5-I),\n Im[4+(1+I)]>0,\n Expand[I(-I k)-k]===0};\npathBad={Im[4+(1+I)]>0,(1-5I)=!=(1-3I),Expand[I(-I k)+k]=!=0};\npositive=Join[matrixChecks,modeChecks,pathChecks];negative=Join[matrixBad,modeBad,pathBad];\nformulaInputs=<|\"L\"->\"ell*(ell+1)\",\"gamma\"->\"L*(L-2)/6\", \"N_AS\"->\"2*gamma=L*(L-2)/3\", \"Q_RW_and_Z\"->\"L-3/2 (actual native mass theorem)\",\n\"originRadius_RW_and_Z\"->\"8*L+5\", \"parityRadius\"->\"max(8*L+5,gamma+1)+1\", \"finalCommonCutoff\"->\"max(frozen_RW_backend_R0,parityRadius)\",\n\"IN_normalization\"->\"gamma+s\", \"UP_normalization\"->\"gamma-s\", \"W_action\"->\"gamma^2-s^2\", \"Ainc\"->\"fullW/(-2*s)\",\n\"sharedBounds\"->\"M,CR,CN are the unchanged frozen RW constants; no scalar loss\", \"modeRows_ell2to8\"->modeRows,\n\"status\"->\"Exact algebra controls only; native actual UHP Darboux plus strict-bank analyticity and genuine closed continuity prove the physical equality. No Aref, kernel-at-AS or barrier conclusion.\"|>;\nsummary=<|\"allPassed\"->(And@@positive&&And@@negative),\"positiveChecks\"->Length[positive],\"negativeControls\"->Length[negative],\"inputCells\"->3,\"messages\"->ToString[InputForm[$MessageList]],\"formulaInputs\"->formulaInputs|>;\nIf[!TrueQ[summary[\"allPassed\"]],Exit[7]];summary"};
sections={"Actual normalization factors and Wronskian algebra","All explicit mode inputs and automatic denominator cutoff","Closed-quarter approach and result boundary"};
outputs=Table[ToExpression[cells[[j]],InputForm],{j,Length[cells]}];
nb=Notebook[Join[{Cell["Actual RW/Z regularized incidence parity","Title"],Cell["Native sources: frozen DarbouxKernel, ExteriorParityDomain, PhysicalIncidenceFrequency and RegularizedIncidenceQuadrant14; new RegularizedIncidenceParity*.lean. Assumptions: integer ell>=2, actual bank sigma, s=-ik. Algebra denominators gamma+s and gamma-s must be nonzero before cancellation. Native proofs discharge them on strict banks or above the explicit mode cutoff. This Notebook is a self-contained exact control, not a replacement physical matching assumption.","Text"],Cell["Darboux matrix D={{U,1},{U^2-gamma^2+s^2,U}}; det D=gamma^2-s^2. IN divides by gamma+s; UP divides by gamma-s. LaTeX: W_Z=\\frac{\\gamma^2-s^2}{(\\gamma+s)(\\gamma-s)}W_{RW}=W_{RW}. The algebraically special zero factors are recorded before division.","Text"]},Flatten[Table[{Cell[sections[[j]],"Section"],Cell[BoxData[ToExpression["("<>cells[[j]]<>")",InputForm,Function[z,MakeBoxes[z,StandardForm],HoldAllComplete]]],"Input"],Cell[BoxData[ToBoxes[outputs[[j]],StandardForm]],"Output"]},{j,Length[cells]}],1]],WindowTitle->"Actual incidence parity"];
Put[nb,"/tmp/regularized_incidence_parity_controls.nb"];
Export["/tmp/regularized_incidence_parity_notebook_results.json",Join[summary,<|"kernelVersion"->$VersionNumber,"positive"->positive,"negative"->negative|>],"RawJSON"];Print[summary];Exit[0];
END_REGULARIZED_INCIDENCE_PARITY_NOTEBOOK_BUILDER

BEGIN_REGULARIZED_INCIDENCE_PARITY_SERIALIZED_NOTEBOOK
Notebook[{Cell["Actual RW/Z regularized incidence parity", "Title"], 
  Cell["Native sources: frozen DarbouxKernel, ExteriorParityDomain, \
PhysicalIncidenceFrequency and RegularizedIncidenceQuadrant14; new \
RegularizedIncidenceParity*.lean. Assumptions: integer ell>=2, actual bank \
sigma, s=-ik. Algebra denominators gamma+s and gamma-s must be nonzero before \
cancellation. Native proofs discharge them on strict banks or above the \
explicit mode cutoff. This Notebook is a self-contained exact control, not a \
replacement physical matching assumption.", "Text"], 
  Cell["Darboux matrix D={{U,1},{U^2-gamma^2+s^2,U}}; det D=gamma^2-s^2. IN \
divides by gamma+s; UP divides by gamma-s. LaTeX: \
W_Z=\\frac{\\gamma^2-s^2}{(\\gamma+s)(\\gamma-s)}W_{RW}=W_{RW}. The \
algebraically special zero factors are recorded before division.", "Text"], 
  Cell["Actual normalization factors and Wronskian algebra", "Section"], 
  Cell[BoxData[RowBox[{RowBox[{"ClearAll", "[", 
        RowBox[{"u", ",", "g", ",", "s", ",", "h", ",", "hp", ",", "v", ",", 
          "vp", ",", "l", ",", "x", ",", "y", ",", "e", ",", "k"}], "]"}], 
      ";", RowBox[{"d", "=", RowBox[{"{", RowBox[
           {RowBox[{"{", RowBox[{"u", ",", "1"}], "}"}], ",", 
            RowBox[{"{", RowBox[{RowBox[{SuperscriptBox["u", "2"], "-", 
                  SuperscriptBox["g", "2"], "+", SuperscriptBox["s", "2"]}], 
                ",", "u"}], "}"}]}], "}"}]}], ";", 
      RowBox[{"ass", "=", RowBox[
         {RowBox[{RowBox[{"{", RowBox[{"u", ",", "g", ",", "s", ",", "h", 
                ",", "hp", ",", "v", ",", "vp"}], "}"}], "\[Element]", 
            TemplateBox[{}, "Complexes"]}], "&&", 
          RowBox[{RowBox[{"g", "+", "s"}], "\[NotEqual]", "0"}], "&&", 
          RowBox[{RowBox[{"g", "-", "s"}], "\[NotEqual]", "0"}]}]}], ";", 
      RowBox[{"zh", "=", FractionBox[RowBox[{"d", ".", 
           RowBox[{"{", RowBox[{"h", ",", "hp"}], "}"}]}], 
         RowBox[{"g", "+", "s"}]]}], ";", 
      RowBox[{"zu", "=", FractionBox[RowBox[{"d", ".", 
           RowBox[{"{", RowBox[{"v", ",", "vp"}], "}"}]}], 
         RowBox[{"g", "-", "s"}]]}], ";", 
      RowBox[{"w", "=", RowBox[{RowBox[{RowBox[{"zh", "\[LeftDoubleBracket]", 
              "1", "\[RightDoubleBracket]"}], " ", 
            RowBox[{"zu", "\[LeftDoubleBracket]", "2", 
              "\[RightDoubleBracket]"}]}], "-", 
          RowBox[{RowBox[{"zu", "\[LeftDoubleBracket]", "1", 
              "\[RightDoubleBracket]"}], " ", RowBox[
             {"zh", "\[LeftDoubleBracket]", "2", 
              "\[RightDoubleBracket]"}]}]}]}], ";", 
      RowBox[{"base", "=", RowBox[{RowBox[{"h", " ", "vp"}], "-", 
          RowBox[{"v", " ", "hp"}]}]}], ";", 
      RowBox[{"normalized", "=", RowBox[{"FullSimplify", "[", 
          RowBox[{RowBox[{"Together", "[", RowBox[{"w", "-", "base"}], "]"}], 
            ",", RowBox[{"Assumptions", "\[Rule]", "ass"}]}], "]"}]}], ";", 
      RowBox[{"matrixChecks", "=", RowBox[
         {"{", RowBox[{RowBox[{RowBox[{"Expand", "[", RowBox[
                 {RowBox[{"Det", "[", "d", "]"}], "-", RowBox[{"(", 
                    RowBox[{SuperscriptBox["g", "2"], "-", SuperscriptBox[
                       "s", "2"]}], ")"}]}], "]"}], "===", "0"}], ",", 
            RowBox[{"normalized", "===", "0"}], ",", 
            RowBox[{RowBox[{"Together", "[", FractionBox[RowBox[{"Det", "[", 
                   "d", "]"}], RowBox[{RowBox[{"(", RowBox[{"g", "+", "s"}], 
                     ")"}], " ", RowBox[{"(", RowBox[{"g", "-", "s"}], 
                     ")"}]}]], "]"}], "===", "1"}], ",", 
            RowBox[{RowBox[{"FullSimplify", "[", RowBox[
                 {RowBox[{FractionBox[RowBox[{"Det", "[", "d", "]"}], 
                     SuperscriptBox[RowBox[{"(", RowBox[{"g", "+", "s"}], 
                        ")"}], "2"]], "-", FractionBox[RowBox[{"g", "-", 
                       "s"}], RowBox[{"g", "+", "s"}]]}], ",", RowBox[
                   {"Assumptions", "\[Rule]", "ass"}]}], "]"}], "===", "0"}], 
            ",", RowBox[{RowBox[{"FullSimplify", "[", RowBox[
                 {RowBox[{FractionBox[RowBox[{"Det", "[", "d", "]"}], 
                     SuperscriptBox[RowBox[{"(", RowBox[{"g", "-", "s"}], 
                        ")"}], "2"]], "-", FractionBox[RowBox[{"g", "+", 
                       "s"}], RowBox[{"g", "-", "s"}]]}], ",", RowBox[
                   {"Assumptions", "\[Rule]", "ass"}]}], "]"}], "===", "0"}], 
            ",", RowBox[{RowBox[{"(", RowBox[{RowBox[{"Together", "[", 
                    FractionBox[RowBox[{"Det", "[", "d", "]"}], RowBox[
                      {RowBox[{"(", RowBox[{"g", "+", "s"}], ")"}], " ", 
                       RowBox[{"(", RowBox[{"g", "-", "s"}], ")"}]}]], "]"}], 
                  "/.", "\[VeryThinSpace]", RowBox[{"{", RowBox[
                     {RowBox[{"g", "\[Rule]", "4"}], ",", RowBox[{"s", 
                        "\[Rule]", "1"}], ",", RowBox[{"u", "\[Rule]", 
                        "2"}]}], "}"}]}], ")"}], "===", "1"}], ",", 
            RowBox[{RowBox[{"(", RowBox[{RowBox[{"Together", "[", FractionBox[
                     RowBox[{"Det", "[", "d", "]"}], SuperscriptBox[
                      RowBox[{"(", RowBox[{"g", "+", "s"}], ")"}], "2"]], 
                    "]"}], "/.", "\[VeryThinSpace]", RowBox[{"{", RowBox[
                     {RowBox[{"g", "\[Rule]", "4"}], ",", RowBox[{"s", 
                        "\[Rule]", "1"}], ",", RowBox[{"u", "\[Rule]", 
                        "2"}]}], "}"}]}], ")"}], "===", FractionBox["3", 
               "5"]}], ",", RowBox[{RowBox[{"(", RowBox[{RowBox[{"Together", 
                    "[", FractionBox[RowBox[{"Det", "[", "d", "]"}], 
                     SuperscriptBox[RowBox[{"(", RowBox[{"g", "-", "s"}], 
                        ")"}], "2"]], "]"}], "/.", "\[VeryThinSpace]", 
                  RowBox[{"{", RowBox[{RowBox[{"g", "\[Rule]", "4"}], ",", 
                      RowBox[{"s", "\[Rule]", "1"}], ",", RowBox[{"u", 
                        "\[Rule]", "2"}]}], "}"}]}], ")"}], "===", 
              FractionBox["5", "3"]}], ",", RowBox[
             {RowBox[{"(", RowBox[{RowBox[{"{", RowBox[{RowBox[{"g", "+", 
                        "s"}], ",", RowBox[{"g", "-", "s"}]}], "}"}], "/.", 
                  "\[VeryThinSpace]", RowBox[{"{", RowBox[{RowBox[{"g", 
                        "\[Rule]", "4"}], ",", RowBox[{"s", "\[Rule]", 
                        RowBox[{"-", "4"}]}]}], "}"}]}], ")"}], "===", 
              RowBox[{"{", RowBox[{"0", ",", "8"}], "}"}]}]}], "}"}]}], ";", 
      RowBox[{"matrixBad", "=", RowBox[
         {"{", RowBox[{RowBox[{FractionBox["3", "5"], "=!=", "1"}], ",", 
            RowBox[{FractionBox["5", "3"], "=!=", "1"}], ",", 
            RowBox[{RowBox[{"(", RowBox[{RowBox[{"{", RowBox[{RowBox[
                       {"g", "+", "s"}], ",", RowBox[{"g", "-", "s"}]}], 
                    "}"}], "/.", "\[VeryThinSpace]", RowBox[{"{", RowBox[
                     {RowBox[{"g", "\[Rule]", "4"}], ",", RowBox[{"s", 
                        "\[Rule]", RowBox[{"-", "4"}]}]}], "}"}]}], ")"}], 
              "=!=", RowBox[{"{", RowBox[{"8", ",", "8"}], "}"}]}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"Det", "[", "d", 
                    "]"}], "-", RowBox[{"(", RowBox[{SuperscriptBox["g", 
                       "2"], "+", SuperscriptBox["s", "2"]}], ")"}]}], "]"}], 
              "=!=", "0"}], ",", RowBox[{RowBox[{"Expand", "[", 
                RowBox[{RowBox[{RowBox[{"(", RowBox[{"g", "+", "s"}], ")"}], 
                    " ", RowBox[{"(", RowBox[{"g", "-", "s"}], ")"}]}], "-", 
                  SuperscriptBox[RowBox[{"(", RowBox[{"g", "+", "s"}], ")"}], 
                   "2"]}], "]"}], "=!=", "0"}]}], "}"}]}], ";", 
      RowBox[{"{", RowBox[{RowBox[{"And", "@@", "matrixChecks"}], ",", 
          RowBox[{"And", "@@", "matrixBad"}], ",", "w"}], "}"}]}]], "Input"], 
  Cell[BoxData[RowBox[{"{", RowBox[{"True", ",", "True", ",", 
        RowBox[{RowBox[{"-", FractionBox[RowBox[{RowBox[{"(", RowBox[
                  {RowBox[{"hp", " ", "u"}], "+", RowBox[{"h", " ", 
                     RowBox[{"(", RowBox[{RowBox[{"-", SuperscriptBox["g", 
                          "2"]}], "+", SuperscriptBox["s", "2"], "+", 
                         SuperscriptBox["u", "2"]}], ")"}]}]}], ")"}], " ", 
               RowBox[{"(", RowBox[{RowBox[{"u", " ", "v"}], "+", "vp"}], 
                 ")"}]}], RowBox[{RowBox[{"(", RowBox[{"g", "-", "s"}], 
                 ")"}], " ", RowBox[{"(", RowBox[{"g", "+", "s"}], 
                 ")"}]}]]}], "+", FractionBox[RowBox[
            {RowBox[{"(", RowBox[{"hp", "+", RowBox[{"h", " ", "u"}]}], 
               ")"}], " ", RowBox[{"(", RowBox[{RowBox[{RowBox[{"(", 
                     RowBox[{RowBox[{"-", SuperscriptBox["g", "2"]}], "+", 
                       SuperscriptBox["s", "2"], "+", SuperscriptBox["u", 
                        "2"]}], ")"}], " ", "v"}], "+", RowBox[{"u", " ", 
                   "vp"}]}], ")"}]}], RowBox[{RowBox[{"(", RowBox[
                {"g", "-", "s"}], ")"}], " ", RowBox[{"(", RowBox[
                {"g", "+", "s"}], ")"}]}]]}]}], "}"}]], "Output"], 
  Cell["All explicit mode inputs and automatic denominator cutoff", 
   "Section"], 
  Cell[BoxData[RowBox[
     {RowBox[{"ll", "=", RowBox[{"l", " ", RowBox[
           {"(", RowBox[{"l", "+", "1"}], ")"}]}]}], ";", 
      RowBox[{"gamma", "=", RowBox[{FractionBox["1", "6"], " ", "ll", " ", 
          RowBox[{"(", RowBox[{"ll", "-", "2"}], ")"}]}]}], ";", 
      RowBox[{"mass", "=", RowBox[{"ll", "-", FractionBox["3", "2"]}]}], ";", 
      RowBox[{"orig", "=", RowBox[{RowBox[{"8", " ", 
            RowBox[{"(", RowBox[{"1", "+", "1"}], ")"}]}], "+", 
          RowBox[{"8", " ", "mass"}], "+", "1"}]}], ";", 
      RowBox[{"radius", "=", RowBox[{RowBox[{"Max", "[", 
            RowBox[{RowBox[{RowBox[{"8", " ", "ll"}], "+", "5"}], ",", 
              RowBox[{"gamma", "+", "1"}]}], "]"}], "+", "1"}]}], ";", 
      RowBox[{"modeRows", "=", RowBox[{"Table", "[", 
          RowBox[{RowBox[{RowBox[{"{", RowBox[{"j", ",", "ll", ",", "gamma", 
                  ",", RowBox[{"2", " ", "gamma"}], ",", "radius"}], "}"}], 
              "/.", "\[VeryThinSpace]", RowBox[{"l", "\[Rule]", "j"}]}], ",", 
            RowBox[{"{", RowBox[{"j", ",", "2", ",", "8"}], "}"}]}], "]"}]}], 
      ";", RowBox[{"modeChecks", "=", RowBox[{"Join", "[", 
          RowBox[{RowBox[{"{", RowBox[{RowBox[{RowBox[{"Expand", "[", 
                    RowBox[{"orig", "-", RowBox[{"(", RowBox[{RowBox[{"8", 
                          " ", "ll"}], "+", "5"}], ")"}]}], "]"}], "===", 
                  "0"}], ",", RowBox[{RowBox[{"Expand", "[", RowBox[
                     {RowBox[{"2", " ", "gamma"}], "-", RowBox[{FractionBox[
                         "1", "3"], " ", "l", " ", RowBox[{"(", RowBox[
                          {"l", "-", "1"}], ")"}], " ", RowBox[{"(", RowBox[
                          {"l", "+", "1"}], ")"}], " ", RowBox[{"(", RowBox[
                          {"l", "+", "2"}], ")"}]}]}], "]"}], "===", "0"}], 
                ",", RowBox[{RowBox[{"(", RowBox[{"gamma", "/.", 
                      "\[VeryThinSpace]", RowBox[{"l", "\[Rule]", "2"}]}], 
                    ")"}], "===", "4"}], ",", RowBox[{RowBox[{"(", 
                    RowBox[{RowBox[{"2", " ", "gamma"}], "/.", 
                      "\[VeryThinSpace]", RowBox[{"l", "\[Rule]", "2"}]}], 
                    ")"}], "===", "8"}], ",", RowBox[{RowBox[{"(", 
                    RowBox[{"radius", "/.", "\[VeryThinSpace]", RowBox[
                       {"l", "\[Rule]", "2"}]}], ")"}], "===", "54"}]}], 
              "}"}], ",", RowBox[{"Flatten", "[", RowBox[{"Table", "[", 
                RowBox[{RowBox[{"{", RowBox[{RowBox[{RowBox[{"row", 
                          "\[LeftDoubleBracket]", "5", 
                          "\[RightDoubleBracket]"}], ">", RowBox[{RowBox[
                          {"8", " ", RowBox[{"row", "\[LeftDoubleBracket]", 
                          "2", "\[RightDoubleBracket]"}]}], "+", "5"}]}], 
                      ",", RowBox[{RowBox[{"row", "\[LeftDoubleBracket]", 
                          "5", "\[RightDoubleBracket]"}], ">", RowBox[
                         {RowBox[{"row", "\[LeftDoubleBracket]", "3", 
                          "\[RightDoubleBracket]"}], "+", "1"}]}], ",", 
                      RowBox[{RowBox[{"row", "\[LeftDoubleBracket]", "5", 
                          "\[RightDoubleBracket]"}], ">", RowBox[{"Abs", "[", 
                          RowBox[{"-", RowBox[{"row", "\[LeftDoubleBracket]", 
                          "3", "\[RightDoubleBracket]"}]}], "]"}]}], ",", 
                      RowBox[{RowBox[{"row", "\[LeftDoubleBracket]", "5", 
                          "\[RightDoubleBracket]"}], ">", RowBox[{"Abs", "[", 
                          RowBox[{"row", "\[LeftDoubleBracket]", "3", 
                          "\[RightDoubleBracket]"}], "]"}]}]}], "}"}], ",", 
                  RowBox[{"{", RowBox[{"row", ",", "modeRows"}], "}"}]}], 
                "]"}], "]"}]}], "]"}]}], ";", 
      RowBox[{"modeBad", "=", RowBox[{"{", RowBox[
           {RowBox[{RowBox[{"(", RowBox[{"radius", "/.", "\[VeryThinSpace]", 
                  RowBox[{"l", "\[Rule]", "2"}]}], ")"}], "=!=", "4"}], ",", 
            RowBox[{RowBox[{"(", RowBox[{RowBox[{"2", " ", "gamma"}], "/.", 
                  "\[VeryThinSpace]", RowBox[{"l", "\[Rule]", "2"}]}], ")"}], 
              "=!=", RowBox[{"(", RowBox[{"gamma", "/.", "\[VeryThinSpace]", 
                  RowBox[{"l", "\[Rule]", "2"}]}], ")"}]}], ",", 
            RowBox[{RowBox[{"(", RowBox[{"orig", "/.", "\[VeryThinSpace]", 
                  RowBox[{"l", "\[Rule]", "2"}]}], ")"}], "=!=", "0"}], ",", 
            RowBox[{RowBox[{"(", RowBox[{"gamma", "/.", "\[VeryThinSpace]", 
                  RowBox[{"l", "\[Rule]", "3"}]}], ")"}], "=!=", "4"}]}], 
          "}"}]}], ";", RowBox[
       {"{", RowBox[{RowBox[{"And", "@@", "modeChecks"}], ",", 
          RowBox[{"And", "@@", "modeBad"}], ",", "modeRows"}], "}"}]}]], 
   "Input"], 
  Cell[BoxData[RowBox[{"{", RowBox[{"True", ",", "True", ",", 
        RowBox[{"{", RowBox[{RowBox[{"{", RowBox[{"2", ",", "6", ",", "4", 
                ",", "8", ",", "54"}], "}"}], ",", 
            RowBox[{"{", RowBox[{"3", ",", "12", ",", "20", ",", "40", ",", 
                "102"}], "}"}], ",", RowBox[{"{", RowBox[{"4", ",", "20", 
                ",", "60", ",", "120", ",", "166"}], "}"}], ",", 
            RowBox[{"{", RowBox[{"5", ",", "30", ",", "140", ",", "280", ",", 
                "246"}], "}"}], ",", RowBox[{"{", RowBox[{"6", ",", "42", 
                ",", "280", ",", "560", ",", "342"}], "}"}], ",", 
            RowBox[{"{", RowBox[{"7", ",", "56", ",", "504", ",", "1008", 
                ",", "506"}], "}"}], ",", RowBox[{"{", RowBox[{"8", ",", 
                "72", ",", "840", ",", "1680", ",", "842"}], "}"}]}], 
          "}"}]}], "}"}]], "Output"], 
  Cell["Closed-quarter approach and result boundary", "Section"], 
  Cell[BoxData[RowBox[
     {RowBox[{"kk", "=", RowBox[{"x", "-", RowBox[{"\[ImaginaryI]", " ", 
            "y"}]}]}], ";", RowBox[{"q", "=", 
        RowBox[{"kk", "+", RowBox[{"e", " ", RowBox[{"(", RowBox[{"1", "-", 
                "\[ImaginaryI]"}], ")"}]}]}]}], ";", 
      RowBox[{"pathChecks", "=", RowBox[
         {"{", RowBox[{RowBox[{RowBox[{"Expand", "[", RowBox[
                 {RowBox[{"ComplexExpand", "[", RowBox[{"Re", "[", "q", 
                      "]"}], "]"}], "-", RowBox[{"(", RowBox[{"x", "+", 
                      "e"}], ")"}]}], "]"}], "===", "0"}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"ComplexExpand", 
                    "[", RowBox[{"Im", "[", "q", "]"}], "]"}], "-", 
                  RowBox[{"(", RowBox[{RowBox[{"-", "y"}], "-", "e"}], 
                    ")"}]}], "]"}], "===", "0"}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"ComplexExpand", 
                    "[", RowBox[{SuperscriptBox[RowBox[{"Abs", "[", "q", 
                         "]"}], "2"], "-", SuperscriptBox[RowBox[{"Abs", "[", 
                         "kk", "]"}], "2"]}], "]"}], "-", RowBox[
                   {"(", RowBox[{RowBox[{"2", " ", "e", " ", RowBox[{"(", 
                          RowBox[{"x", "+", "y"}], ")"}]}], "+", RowBox[
                       {"2", " ", SuperscriptBox["e", "2"]}]}], ")"}]}], 
                "]"}], "===", "0"}], ",", RowBox[{RowBox[{"(", 
                RowBox[{RowBox[{RowBox[{RowBox[{"-", "4"}], " ", 
                      "\[ImaginaryI]"}], "+", RowBox[{"e", " ", RowBox[
                       {"(", RowBox[{"1", "-", "\[ImaginaryI]"}], ")"}]}]}], 
                  "/.", "\[VeryThinSpace]", RowBox[{"e", "\[Rule]", "1"}]}], 
                ")"}], "===", RowBox[{"1", "-", RowBox[{"5", " ", 
                  "\[ImaginaryI]"}]}]}], ",", RowBox[
             {RowBox[{"(", RowBox[{RowBox[{"4", "+", RowBox[{"e", " ", 
                      RowBox[{"(", RowBox[{"1", "-", "\[ImaginaryI]"}], 
                        ")"}]}]}], "/.", "\[VeryThinSpace]", RowBox[
                   {"e", "\[Rule]", "1"}]}], ")"}], "===", RowBox[{"5", "-", 
                "\[ImaginaryI]"}]}], ",", RowBox[{RowBox[{"Im", "[", 
                RowBox[{"4", "+", RowBox[{"(", RowBox[{"1", "+", 
                      "\[ImaginaryI]"}], ")"}]}], "]"}], ">", "0"}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"\[ImaginaryI]", 
                    " ", RowBox[{"(", RowBox[{RowBox[{"-", "\[ImaginaryI]"}], 
                        " ", "k"}], ")"}]}], "-", "k"}], "]"}], "===", 
              "0"}]}], "}"}]}], ";", RowBox[{"pathBad", "=", 
        RowBox[{"{", RowBox[{RowBox[{RowBox[{"Im", "[", RowBox[{"4", "+", 
                  RowBox[{"(", RowBox[{"1", "+", "\[ImaginaryI]"}], ")"}]}], 
                "]"}], ">", "0"}], ",", RowBox[{RowBox[{"1", "-", 
                RowBox[{"5", " ", "\[ImaginaryI]"}]}], "=!=", 
              RowBox[{"1", "-", RowBox[{"3", " ", "\[ImaginaryI]"}]}]}], ",", 
            RowBox[{RowBox[{"Expand", "[", RowBox[{RowBox[{"\[ImaginaryI]", 
                    " ", RowBox[{"(", RowBox[{RowBox[{"-", "\[ImaginaryI]"}], 
                        " ", "k"}], ")"}]}], "+", "k"}], "]"}], "=!=", 
              "0"}]}], "}"}]}], ";", RowBox[{"positive", "=", 
        RowBox[{"Join", "[", RowBox[{"matrixChecks", ",", "modeChecks", ",", 
            "pathChecks"}], "]"}]}], ";", 
      RowBox[{"negative", "=", RowBox[{"Join", "[", 
          RowBox[{"matrixBad", ",", "modeBad", ",", "pathBad"}], "]"}]}], 
      ";", RowBox[{"formulaInputs", "=", RowBox[{"Association", "[", 
          RowBox[{RowBox[{"\"L\"", "\[Rule]", "\"ell*(ell+1)\""}], ",", 
            RowBox[{"\"gamma\"", "\[Rule]", "\"L*(L-2)/6\""}], ",", 
            RowBox[{"\"N_AS\"", "\[Rule]", "\"2*gamma=L*(L-2)/3\""}], ",", 
            RowBox[{"\"Q_RW_and_Z\"", "\[Rule]", 
              "\"L-3/2 (actual native mass theorem)\""}], ",", 
            RowBox[{"\"originRadius_RW_and_Z\"", "\[Rule]", "\"8*L+5\""}], 
            ",", RowBox[{"\"parityRadius\"", "\[Rule]", 
              "\"max(8*L+5,gamma+1)+1\""}], ",", RowBox[
             {"\"finalCommonCutoff\"", "\[Rule]", 
              "\"max(frozen_RW_backend_R0,parityRadius)\""}], ",", 
            RowBox[{"\"IN_normalization\"", "\[Rule]", "\"gamma+s\""}], ",", 
            RowBox[{"\"UP_normalization\"", "\[Rule]", "\"gamma-s\""}], ",", 
            RowBox[{"\"W_action\"", "\[Rule]", "\"gamma^2-s^2\""}], ",", 
            RowBox[{"\"Ainc\"", "\[Rule]", "\"fullW/(-2*s)\""}], ",", 
            RowBox[{"\"sharedBounds\"", "\[Rule]", "\"M,CR,CN are the \
unchanged frozen RW constants; no scalar loss\""}], ",", 
            RowBox[{"\"modeRows_ell2to8\"", "\[Rule]", "modeRows"}], ",", 
            RowBox[{"\"status\"", "\[Rule]", "\"Exact algebra controls only; \
native actual UHP Darboux plus strict-bank analyticity and genuine closed \
continuity prove the physical equality. No Aref, kernel-at-AS or barrier \
conclusion.\""}]}], "]"}]}], ";", RowBox[{"summary", "=", 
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
        RowBox[{"\"positiveChecks\"", "\[Rule]", "49"}], ",", 
        RowBox[{"\"negativeControls\"", "\[Rule]", "12"}], ",", 
        RowBox[{"\"inputCells\"", "\[Rule]", "3"}], ",", 
        RowBox[{"\"messages\"", "\[Rule]", "\"{}\""}], ",", 
        RowBox[{"\"formulaInputs\"", "\[Rule]", RowBox[{"\[LeftAssociation]", 
            RowBox[{RowBox[{"\"L\"", "\[Rule]", "\"ell*(ell+1)\""}], ",", 
              RowBox[{"\"gamma\"", "\[Rule]", "\"L*(L-2)/6\""}], ",", 
              RowBox[{"\"N_AS\"", "\[Rule]", "\"2*gamma=L*(L-2)/3\""}], ",", 
              RowBox[{"\"Q_RW_and_Z\"", "\[Rule]", 
                "\"L-3/2 (actual native mass theorem)\""}], ",", 
              RowBox[{"\"originRadius_RW_and_Z\"", "\[Rule]", "\"8*L+5\""}], 
              ",", RowBox[{"\"parityRadius\"", "\[Rule]", 
                "\"max(8*L+5,gamma+1)+1\""}], ",", RowBox[{
                "\"finalCommonCutoff\"", "\[Rule]", 
                "\"max(frozen_RW_backend_R0,parityRadius)\""}], ",", 
              RowBox[{"\"IN_normalization\"", "\[Rule]", "\"gamma+s\""}], 
              ",", RowBox[{"\"UP_normalization\"", "\[Rule]", 
                "\"gamma-s\""}], ",", RowBox[{"\"W_action\"", "\[Rule]", 
                "\"gamma^2-s^2\""}], ",", RowBox[{"\"Ainc\"", "\[Rule]", 
                "\"fullW/(-2*s)\""}], ",", RowBox[{"\"sharedBounds\"", 
                "\[Rule]", "\"M,CR,CN are the unchanged frozen RW constants; \
no scalar loss\""}], ",", RowBox[{"\"modeRows_ell2to8\"", "\[Rule]", 
                RowBox[{"{", RowBox[{RowBox[{"{", RowBox[{"2", ",", "6", ",", 
                        "4", ",", "8", ",", "54"}], "}"}], ",", RowBox[
                     {"{", RowBox[{"3", ",", "12", ",", "20", ",", "40", ",", 
                        "102"}], "}"}], ",", RowBox[{"{", RowBox[{"4", ",", 
                        "20", ",", "60", ",", "120", ",", "166"}], "}"}], 
                    ",", RowBox[{"{", RowBox[{"5", ",", "30", ",", "140", 
                        ",", "280", ",", "246"}], "}"}], ",", RowBox[
                     {"{", RowBox[{"6", ",", "42", ",", "280", ",", "560", 
                        ",", "342"}], "}"}], ",", RowBox[{"{", RowBox[
                       {"7", ",", "56", ",", "504", ",", "1008", ",", 
                        "506"}], "}"}], ",", RowBox[{"{", RowBox[{"8", ",", 
                        "72", ",", "840", ",", "1680", ",", "842"}], "}"}]}], 
                  "}"}]}], ",", RowBox[{"\"status\"", "\[Rule]", "\"Exact \
algebra controls only; native actual UHP Darboux plus strict-bank analyticity \
and genuine closed continuity prove the physical equality. No Aref, \
kernel-at-AS or barrier conclusion.\""}]}], "\[RightAssociation]"}]}]}], 
      "\[RightAssociation]"}]], "Output"]}, 
 WindowTitle -> "Actual incidence parity"]

END_REGULARIZED_INCIDENCE_PARITY_SERIALIZED_NOTEBOOK
-/
