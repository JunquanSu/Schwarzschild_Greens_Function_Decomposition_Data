import RWZ.StaticInfinityGreen
import RWZ.StaticInfinityEll2

/-!
Self-contained Mathematica replay specification (retained, not executed by
this Lean module; all exact claims below are kernel checked). No frequency
limit is tested or asserted.

ClearAll[q, x, l, m, pp, gg, uu, zz, dx, b, up, wr];
pp[l_Integer,q_] := q^3 Sum[Binomial[l-2,m] Binomial[l+2+m,m]
  (q-1)^m,{m,0,l-2}];
gg[l_Integer] := l (l+1) (l (l+1)-2)/6;
uu[l_Integer,q_] := gg[l]+3 (q-1)/(q^2 ((l (l+1)-2) q+3));
zz[l_Integer,q_] := Together[((q-1)/q (D[pp[l,x],x]/.x->q)+uu[l,q] pp[l,q])/gg[l]];
dx[f_] := (q-1)/q D[f,q];
b = Log[q/(q-1)]-1/q-1/(2 q^2)-1/(3 q^3)-1/(4 q^4);
up = 5 q^3 b;
wr = Together[q^3 dx[up]-up dx[q^3]];
{Together[D[b,q]+1/(q^5 (q-1))],wr,
 Together[dx[dx[up]]-(1-1/q)/q^2 (6-3/q) up],
 Limit[q^2 up,q->Infinity],Limit[dx[up],q->Infinity]}
Expected {0,-5,0,1,0}.
Table[{l,Factorial[2l]/(Factorial[l-2] Factorial[l+2]),
 Limit[pp[l,q]/q^(l+1),q->Infinity],
 Limit[zz[l,q]/q^(l+1),q->Infinity]}, {l,2,5}]
Expected {{2,1,1,1},{3,6,6,6},{4,28,28,28},{5,120,120,120}}.
Table[Together[D[b+1/(m q^m),q]+1/(q^5 (q-1))] =!= 0,{m,1,4}]
Expected {True,True,True,True}: deleting any printed subtraction fails.
The explicit coefficients used here and in Lean are B_m=Choose[l-2,m]
Choose[l+2+m,m], m=0..l-2; all four ell2 logarithmic subtractions are printed.
-/

namespace RWZ
open Set Filter
open scoped Topology

theorem static_infinity_ell3_normalization : staticInfinityNormalization 3 = 42 := by
  unfold staticInfinityNormalization staticInfinityLeading staticRWHorizonPolynomial
  rw [static_rw_polynomial_leading]
  norm_num

theorem static_infinity_ell2_candidate_ode (x : ℝ) :
    HasDerivAt (deriv (fun y => staticInfinityEll2Radius (exteriorRho y)))
      (physicalRW 6 x*staticInfinityEll2Radius (exteriorRho x)) x := by
  have he : staticInfinityMode .axial 2 = fun y => staticInfinityEll2Radius (exteriorRho y) :=
    funext static_infinity_ell2_actual_mode
  have h := static_infinity_actual_mode_ode .axial 2 (by norm_num) x
  rw [he] at h
  simpa only [physicalPotential,multipoleL,Nat.cast_ofNat,show (2:ℝ)*(2+1)=6 by norm_num] using h

theorem static_infinity_ell2_candidate_unit :
    Tendsto (fun x => exteriorRho x^2*staticInfinityEll2Radius (exteriorRho x)) atTop (𝓝 1) := by
  simpa only [static_infinity_ell2_actual_mode] using static_infinity_actual_mode_normalized .axial 2 (by norm_num)

theorem static_infinity_ell2_candidate_derivative_decay :
    Tendsto (deriv (fun y => staticInfinityEll2Radius (exteriorRho y))) atTop (𝓝 0) := by
  have he : staticInfinityMode .axial 2 = fun y => staticInfinityEll2Radius (exteriorRho y) :=
    funext static_infinity_ell2_actual_mode
  rw [←he]
  exact static_infinity_actual_mode_derivative_decay .axial 2 (by norm_num)

theorem static_infinity_wrong_w_sign_rejected : staticInfinityNormalization 2 ≠ -5 := by
  rw [static_infinity_ell2_normalization]
  norm_num

theorem static_infinity_wrong_factor_two_rejected : staticInfinityNormalization 2 ≠ 10 := by
  rw [static_infinity_ell2_normalization]
  norm_num

theorem static_infinity_missing_leading_rejected : staticInfinityNormalization 3 ≠ 7 := by
  rw [static_infinity_ell3_normalization]
  norm_num

theorem static_infinity_wrong_green_jump_rejected (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (y : ℝ) :
    derivWithin (fun x => staticInfinityGreen p ell hell x y) (Ici y) y-
      derivWithin (fun x => staticInfinityGreen p ell hell x y) (Iic y) y ≠ -1 := by
  rw [static_infinity_green_source_jump]
  norm_num

/-- Adding back any one of the finite subtractions changes the defining
tail derivative. This also covers all four supplied ell2 coefficients. -/
theorem static_infinity_ell2_modified_bracket_derivative (j : ℕ) (r : ℝ) (hr : 1 < r) :
    HasDerivAt (fun q => staticInfinityEll2Bracket q+(q^j)⁻¹/(j:ℝ))
      (-1/(r^5*(r-1))-((j:ℝ)*r^(j-1)/(r^j)^2)/(j:ℝ)) r := by
  have hr0 : r ≠ 0 := by linarith
  have hd := (static_infinity_ell2_bracket_derivative r hr).add
    ((((hasDerivAt_id r).pow j).inv (pow_ne_zero _ hr0)).div_const (j:ℝ))
  simp only [id_eq] at hd
  convert hd using 1
  ring

theorem static_infinity_ell2_missing_subtraction_rejected (j : ℕ) (hj : 0 < j) :
    deriv (fun q => staticInfinityEll2Bracket q+(q^j)⁻¹/(j:ℝ)) 2 ≠ -1/32 := by
  rw [(static_infinity_ell2_modified_bracket_derivative j 2 (by norm_num)).deriv]
  have hjr : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hm : 0 < ((j:ℝ)*(2:ℝ)^(j-1)/((2:ℝ)^j)^2)/(j:ℝ) := by positivity
  norm_num only [pow_succ,pow_zero,sub_self,sub_zero,one_mul,Nat.cast_ofNat] at *
  norm_num
  linarith

end RWZ
