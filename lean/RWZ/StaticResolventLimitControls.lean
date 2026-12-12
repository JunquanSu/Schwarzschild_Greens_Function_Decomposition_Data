import RWZ.StaticResolventLimit
import RWZ.StaticInfinityControls
import RWZ.StaticHorizonPolarControls
import RWZ.ComplexHorizonControls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Self-contained exact Mathematica replay specification. Retained source only;
no CAS result is a Lean premise and no new physical Taylor data are fitted.

ClearAll[x,y,s,z,a,h,u,w,q,j,r,b,pr,ur];
h = Exp[s x]; u = Exp[-s x];
w = Together[h D[u,x]-u D[h,x]];
q = Together[D[u/h,x]-w/h^2];
{w,q,Integrate[Exp[-2 s z],{z,a,Infinity},Assumptions->s>0],
 Limit[-Exp[-s (y-x)]/(2s),s->0,Direction->"FromAbove",Assumptions->x<y]}
Expected {-2s,0,Exp[-2s a]/(2s),-Infinity}.
This free control deliberately has no finite static tail: P=1 fails the
physical inverse-square integrability used in the theorem.
b = Log[r/(r-1)]-1/r-1/(2r^2)-1/(3r^3)-1/(4r^4);
pr = r^3; ur = 5 r^3 b;
{Together[-pr ur/5 /. r->2]-(131/3-64 Log[2]),
 Together[1/( (2/2)^2)-4/(2^2)],
 Together[(1-Exp[-2])/2-(1-Exp[-2])],
 Together[D[u/h,x]+w/h^2]}
Expected first two 0; final two nonzero: wrong denominator and sign fail.
All physical finite coefficients consumed from StaticInfinity are explicitly
B_j=Binomial[ell-2,j] Binomial[ell+2+j,j], j=0..ell-2,
P_RW=r^3 Sum[B_j (r-1)^j], C=(2ell)!/((ell-2)!(ell+2)!),
gamma=L(L-2)/6, L=ell(ell+1), U=gamma+3(r-1)/(r^2((L-2)r+3)),
P_Z=((r-1)P_RW'/r+U P_RW)/gamma. No new numerical coefficient input.
-/

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

theorem static_resolvent_kernel_sample :
    (complexHorizonKernel (1:ℂ) 1 0).re = (1-Real.exp (-2))/2 := by
  have h := congrArg Complex.re (static_resolvent_kernel_real 1 1 0)
  norm_num [Complex.exp_re] at h
  exact h

theorem static_resolvent_kernel_sample_positive : 0 < (complexHorizonKernel (1:ℂ) 1 0).re := by
  rw [static_resolvent_kernel_sample]
  have he := Real.exp_lt_one_iff.mpr (by norm_num : (-2:ℝ)<0)
  linarith

theorem static_resolvent_majorant_four_sharp :
    (((1:ℝ)^2)⁻¹ = 4*((2:ℝ)^2)⁻¹) ∧ ¬(((1:ℝ)^2)⁻¹ ≤ ((2:ℝ)^2)⁻¹) := by norm_num

theorem static_resolvent_free_in (s x : ℝ) : staticResolventIN (fun _ => 0) s x = Real.exp (s*x) := by
  unfold staticResolventIN
  rw [complex_horizon_zero_jost]
  have he : (s:ℂ)*(x:ℂ) = ((s*x:ℝ):ℂ) := by push_cast; rfl
  rw [he,←Complex.ofReal_exp,Complex.ofReal_re]

theorem static_resolvent_free_tail {s : ℝ} (hs : 0 < s) (a : ℝ) :
    staticInfinityTail (staticResolventIN (fun _ => 0) s) a = Real.exp (-2*s*a)/(2*s) := by
  have he : (fun x => (Real.exp (s*x)^2)⁻¹) = fun x => Real.exp ((-2*s)*x) := by
    funext x
    rw [pow_two,←Real.exp_add,←Real.exp_neg]
    congr 1
    ring
  simp only [staticInfinityTail,static_resolvent_free_in]
  rw [he,integral_exp_mul_Ioi (show -2*s < 0 by linarith)]
  ring

theorem static_resolvent_free_tail_sample : staticInfinityTail (staticResolventIN (fun _ => 0) 1) 0 = 1/2 := by
  rw [static_resolvent_free_tail (by norm_num)]
  norm_num

theorem static_resolvent_static_tail_positive (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) :
    0 < staticInfinityTail (staticInfinityHorizon p ell) a := by
  have hi := static_infinity_actual_tail_finite p ell hell a
  have hsupport : Function.support (fun x => (staticInfinityHorizon p ell x^2)⁻¹) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact inv_ne_zero (pow_ne_zero _ (static_resolvent_static_positive p ell hell x).ne')
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun x =>
    inv_nonneg.mpr (sq_nonneg (staticInfinityHorizon p ell x)))) hi).mpr
  rw [hsupport,univ_inter]
  simp

theorem static_resolvent_static_kernel_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    staticInfinityGreen p ell hell x y ≠ 0 := by
  rw [static_resolvent_static_kernel_reduction]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (static_resolvent_static_positive p ell hell _).ne')
    · exact Complex.ofReal_ne_zero.mpr (static_resolvent_static_positive p ell hell _).ne'
  · exact Complex.ofReal_ne_zero.mpr (static_resolvent_static_tail_positive p ell hell _).ne'

theorem static_resolvent_ell2_static_value :
    staticInfinityGreen .axial 2 (by norm_num) 2 2 = ((131/3-64*Real.log 2:ℝ):ℂ) := by
  rw [static_infinity_green_formula,min_self,max_self,static_infinity_ell2_actual_mode,
    static_infinity_ell2_normalization,static_polar_rho_two]
  norm_num [staticInfinityHorizon,static_horizon_ell2_polynomial,staticInfinityEll2Radius,staticInfinityEll2Bracket,static_polar_rho_two]
  <;> ring

theorem static_resolvent_ell2_actual_limit :
    Tendsto (fun s => staticResolventPhysicalKernel .axial 2 s 2 2) (𝓝[>] (0:ℝ))
      (𝓝 (((131/3-64*Real.log 2:ℝ):ℂ))) := by
  simpa only [static_resolvent_ell2_static_value] using static_resolvent_actual_full_limit .axial 2 (by norm_num) 2 2

theorem static_resolvent_ell2_local_value :
    Tendsto (fun s => staticResolventHorizon .axial 2 (by norm_num) s 2) (𝓝 (0:ℝ)) (𝓝 8) := by
  have h := static_resolvent_horizon_local_limit .axial 2 (by norm_num) 2
  norm_num [staticInfinityHorizon,static_horizon_ell2_polynomial,static_polar_rho_two] at h
  exact h

end RWZ
