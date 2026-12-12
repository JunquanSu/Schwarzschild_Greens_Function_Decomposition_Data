import RWZ.StaticHorizonPolar
import RWZ.StaticHorizonControls

/-! Self-contained Mathematica replay specification for MAIN's separate
Notebook. These comments do not supply an axiom or an evaluation oracle.
The exact identities/controls below are checked by Lean.

ClearAll[rw0, ll, gam, uu, zz, vZ, q, x, m];
ll[l_Integer] := l (l+1);
gam[l_Integer] := ll[l] (ll[l]-2)/6;
rw0[l_Integer,q_] := q^3 Sum[Binomial[l-2,m] Binomial[l+2+m,m] (q-1)^m,{m,0,l-2}];
uu[l_Integer,q_] := gam[l]+3(q-1)/(q^2 ((ll[l]-2) q+3));
zz[l_Integer,q_] := Together[((q-1)/q (D[rw0[l,x],x]/.x->q)+uu[l,q] rw0[l,q])/gam[l]];
vZ[l_Integer,q_] := With[{a=(ll[l]-2)/2,z=1/q},
 (1-z) z^2 (8 a^2 (a+1)+12 a^2 z+18 a z^2+9 z^3)/(2 a+3 z)^2];
Table[{l,Together[zz[l,1]],Together[((q-1)/q)^2 D[zz[l,q],{q,2}]+
 ((q-1)/q)/q^2 D[zz[l,q],q]-vZ[l,q] zz[l,q]]},{l,2,5}]
Together[zz[2,q]-q (4q^3+6q^2-3)/(4q+3)]
{zz[2,2],zz[3,2]}
Expected: {{2,1,0},{3,1,0},{4,1,0},{5,1,0}}, 0, {106/11,1366/23}.
All finite RW coefficients, index ranges, U and gamma are explicit above.
-/
namespace RWZ
open Polynomial Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

theorem static_polar_radius_unit (ell : ℕ) (hell : 2 ≤ ell) : staticPolarRadius ell 1 = 1 := by
  have hP : (staticRWHorizonPolynomial ell).eval 1 = 1 := static_rw_polynomial_unit (ell-2)
  simp [staticPolarRadius,staticPolarURadius,hP,ne_of_gt (static_polar_gamma_positive (multipole_L_bound ell hell))]

theorem static_polar_ell2_radius (r : ℝ) (hr : 1 < r) :
    staticPolarRadius 2 r = r*(4*r^3+6*r^2-3)/(4*r+3) := by
  have hr0 : r ≠ 0 := by linarith
  have hd : 4*r+3 ≠ 0 := by linarith
  norm_num [staticPolarRadius,static_horizon_ell2_polynomial,staticPolarURadius,multipoleL,darbouxGamma,derivative_pow]
  field_simp [hr0,hd]
  <;> ring

theorem static_polar_ell2_value : staticPolarRadius 2 2 = 106/11 := by
  rw [static_polar_ell2_radius 2 (by norm_num)]
  norm_num

theorem static_polar_ell3_value : staticPolarRadius 3 2 = 1366/23 := by
  norm_num [staticPolarRadius,static_horizon_ell3_polynomial,staticPolarURadius,multipoleL,darbouxGamma,
    derivative_mul,derivative_pow]

theorem static_polar_rho_two : exteriorRho 2 = 2 := by
  have h := congrArg Subtype.val (tortoiseOrderIso.symm_apply_apply ⟨2,by norm_num⟩)
  change exteriorRho (tortoise 2) = 2 at h
  norm_num [tortoise] at h
  exact h

/-- A concrete value of the actual canonical Zerilli solution, rather than
a rational candidate whose physical identification is left as a premise. -/
theorem static_polar_actual_ell2_value :
    canonicalHorizon (physicalZerilliExpansion 2 (by norm_num)) 0 2 = (106/11:ℂ) := by
  have h := static_polar_canonical_radius 2 (by decide) 2
  rw [static_polar_rho_two,static_polar_ell2_value] at h
  norm_num [multipoleL] at h
  exact h

theorem static_polar_missing_gamma_rejected :
    darbouxGamma (multipoleL 2)*staticPolarRadius 2 2 ≠ 106/11 := by
  rw [static_polar_ell2_value]
  norm_num [multipoleL,darbouxGamma]

theorem static_polar_wrong_derivative_sign_rejected :
    (((-(3*(2:ℝ)^2))*((2-1)/2)+staticPolarURadius 6 2*2^3)/darbouxGamma 6) ≠ staticPolarRadius 2 2 := by
  rw [static_polar_ell2_value]
  norm_num [staticPolarURadius,darbouxGamma]

theorem static_polar_field_not_RW_control : staticPolarRadius 2 2 ≠ 8 := by
  rw [static_polar_ell2_value]
  norm_num

end RWZ
