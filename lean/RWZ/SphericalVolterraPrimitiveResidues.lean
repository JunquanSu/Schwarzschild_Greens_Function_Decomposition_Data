import RWZ.SphericalVolterraPrimitiveForcing
import Mathlib.Analysis.Asymptotics.Lemmas

namespace RWZ.SphericalVolterraPrimitive
open Complex Set Filter Asymptotics
open scoped Topology

/-- A Laurent principal part at zero with at most a double pole.
The residue is the coefficient a1 of w^-1; the analytic remainder is supplied. -/
def HasLaurentPrincipalPart (f : ℂ→ℂ) (a2 a1 : ℂ) : Prop :=
  ∃ R : ℂ→ℂ, AnalyticAt ℂ R 0 ∧
    f=ᶠ[𝓝[≠] (0:ℂ)] fun w => a2/w^2+a1/w+R w

theorem laurent_principal_part_unique {f : ℂ→ℂ} {a2 a1 b2 b1 : ℂ}
    (ha : HasLaurentPrincipalPart f a2 a1) (hb : HasLaurentPrincipalPart f b2 b1) :
    a2=b2 ∧ a1=b1 := by
  obtain ⟨R,hR,ha⟩ := ha
  obtain ⟨S,hS,hb⟩ := hb
  have he : (fun w : ℂ => a2+a1*w+w^2*R w)=ᶠ[𝓝[≠] (0:ℂ)]
      (fun w => b2+b1*w+w^2*S w) := by
    filter_upwards [ha,hb,self_mem_nhdsWithin] with w ha hb hw
    change w≠0 at hw
    have h := ha.symm.trans hb
    field_simp [hw] at h
    apply mul_left_cancel₀ hw
    linear_combination h
  have hL : AnalyticAt ℂ (fun w : ℂ => a2+a1*w+w^2*R w) 0 := by fun_prop
  have hD : AnalyticAt ℂ (fun w : ℂ => b2+b1*w+w^2*S w) 0 := by fun_prop
  have he' : (fun w : ℂ => a2+a1*w+w^2*R w)=ᶠ[𝓝 (0:ℂ)]
      (fun w => b2+b1*w+w^2*S w) :=
    (hL.frequently_eq_iff_eventually_eq hD).mp he.frequently
  have hval := he'.eq_of_nhds
  have hdR : HasDerivAt (fun w : ℂ => a2+a1*w+w^2*R w) a1 0 := by
    convert ((hasDerivAt_const (0:ℂ) a2).add ((hasDerivAt_id 0).const_mul a1)).add
      (((hasDerivAt_id (0:ℂ)).pow 2).mul hR.differentiableAt.hasDerivAt) using 1
    simp
  have hdS : HasDerivAt (fun w : ℂ => b2+b1*w+w^2*S w) b1 0 := by
    convert ((hasDerivAt_const (0:ℂ) b2).add ((hasDerivAt_id 0).const_mul b1)).add
      (((hasDerivAt_id (0:ℂ)).pow 2).mul hS.differentiableAt.hasDerivAt) using 1
    simp
  exact ⟨by simpa using hval,(hdR.congr_of_eventuallyEq he'.symm).unique hdS⟩

theorem kernel_square_residue (ell : ℕ) (hell : 1≤ell) :
    HasLaurentPrincipalPart (fun w => kernel ell w/w^2) 0 (1/((2*ell+1:ℕ):ℂ)) := by
  refine ⟨fun w => w*kernelRemainder ell w,
    analyticAt_id.mul (kernel_remainder_analytic ell hell),?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  change w≠0 at hw
  simpa only [zero_div,zero_add] using kernel_div_square ell hell hw

theorem kernel_cube_residue (ell : ℕ) (hell : 1≤ell) :
    HasLaurentPrincipalPart (fun w => kernel ell w/w^3) (1/((2*ell+1:ℕ):ℂ)) 0 := by
  refine ⟨kernelRemainder ell,kernel_remainder_analytic ell hell,?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  change w≠0 at hw
  simpa only [zero_div,add_zero] using kernel_div_cube ell hell hw

theorem forcing_residue (ell : ℕ) (hell : 1≤ell) :
    HasLaurentPrincipalPart (forcing ell)
      ((3-(ell:ℂ)*((ell:ℂ)+2))/((2*ell+1:ℕ):ℂ)) 1 :=
  ⟨forcingRemainder ell,forcing_remainder_analytic ell hell,forcing_principal_part ell hell⟩

theorem kernel_cubic_bigO (ell : ℕ) (hell : 1≤ell) :
    (fun w : ℂ => kernel ell w-w/((2*ell+1:ℕ):ℂ)) =O[𝓝 (0:ℂ)] (fun w => w^3) := by
  have hR := (kernel_remainder_analytic ell hell).continuousAt.tendsto.isBigO_one ℂ
  have h := (isBigO_refl (fun w : ℂ => w^3) (𝓝 (0:ℂ))).mul hR
  convert h using 1
  · funext w
    rw [kernel_cubic_remainder ell hell]
    ring
  · funext w
    simp

end RWZ.SphericalVolterraPrimitive
