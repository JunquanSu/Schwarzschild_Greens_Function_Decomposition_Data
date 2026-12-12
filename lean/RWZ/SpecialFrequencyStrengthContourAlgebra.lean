import RWZ.SpecialFrequencyStrengthContourActualAS

namespace RWZ
open Polynomial
set_option maxHeartbeats 3500000

noncomputable def strengthContourLog0 : ℂ := -1356677505225/274877906944
noncomputable def strengthContourLog1 : ℂ := -94501215/274877906944
noncomputable def strengthContourRationalNumerator : Polynomial ℂ :=
  C (9541534256245/2199023255552)-C (6602113578865/137438953472)*X+
  C (138264402920415/549755813888)*X^2-C (228593000378155/274877906944)*X^3+
  C (2148858838269025/1099511627776)*X^4-C (955238302646343/274877906944)*X^5+
  C (2664132760049881/549755813888)*X^6-C (1486116264002747/274877906944)*X^7+
  C (5107097349/1048576)*X^8-C (465012973/131072)*X^9+
  C (68100091/32768)*X^10-C (3960129/4096)*X^11+C (715829/2048)*X^12-
  C (24259/256)*X^13+C (1161/64)*X^14-C (35/16)*X^15+C (1/8)*X^16

/-- A finite polynomial identity proves the ACTUAL source density's
logarithmic coefficients. The printed numbers are verified, not axioms. -/
theorem strength_contour_polynomial_primitive (r : ℂ) :
    r*((r-1)*(8*strengthContourRationalNumerator.eval r+
      strengthContourRationalNumerator.derivative.eval r)-8*strengthContourRationalNumerator.eval r) =
      (coNumerator.eval r)^2-strengthContourLog0*(r-1)^9-strengthContourLog1*r*(r-1)^8 := by
  norm_num [strengthContourRationalNumerator,coNumerator,strengthContourLog0,strengthContourLog1,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow]
  <;> ring

end RWZ

/-! Exact saved derivation Notebook. This solves only the finite polynomial
identity; no physical contour, path, endpoint or q derivative is assumed.
Notebook[{Cell["Actual AS density rational primitive certificate", "Title"],
Cell["P9 is the frozen actual outgoing numerator. Solve the exact finite identity for T16. The differential of exp(8r)T16/(r-1)^8 leaves precisely exp(8r)(a/r+b/(r-1)). Lean verifies the polynomial identity independently of Solve. Original rho(rho-1) was a temporary MAIN HYPOTHESIS, not an article claim.", "Text"],
Cell[BoxData["ClearAll[r,t,k];p=-1164765/524288+1941275r/131072-388255r^2/8192+388255r^3/4096-132149r^4/1024+31345r^5/256-80r^6+275r^7/8-35r^8/4+r^9;a=-1356677505225/274877906944;b=-94501215/274877906944;tt=Sum[t[k]r^k,{k,0,16}];pol=Expand[r((r-1)(8tt+D[tt,r])-8tt)-p^2+a(r-1)^9+b r(r-1)^8];sol=First[Solve[Thread[CoefficientList[pol,r]==0],Table[t[k],{k,0,16}]]];Print[InputForm[Table[t[k]/.sol,{k,0,16}]]];Print[Together[pol/.sol]];Quit[]"], "Input"],Cell[BoxData["InputForm[{9541534256245/2199023255552, -6602113578865/137438953472, 138264402920415/549755813888, -228593000378155/274877906944, 2148858838269025/1099511627776, -955238302646343/274877906944, 2664132760049881/549755813888, -1486116264002747/274877906944, 5107097349/1048576, -465012973/131072, 68100091/32768, -3960129/4096, 715829/2048, -24259/256, 1161/64, -35/16, 1/8}]\n0"], "Output"]}]
-/
