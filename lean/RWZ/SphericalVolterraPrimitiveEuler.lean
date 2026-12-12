import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace RWZ.SphericalVolterraPrimitive
open Complex Set Filter
open scoped Topology

theorem analytic_dslope_zero {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  rcases hf with ⟨p,hp⟩
  exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩

theorem factor_dslope_zero {f : ℂ→ℂ} (hz : f 0=0) :
    f=fun z => z*dslope f 0 z := by
  funext z
  simpa only [sub_zero,smul_eq_mul,hz] using (sub_smul_dslope f 0 z).symm

theorem deriv_factor_dslope {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hz : f 0=0) :
    (fun z => deriv f z)=ᶠ[𝓝 (0:ℂ)]
      (fun z => dslope f 0 z+z*deriv (dslope f 0) z) := by
  have hg := analytic_dslope_zero hf
  filter_upwards [hg.eventually_analyticAt] with z hz'
  conv_lhs => rw [factor_dslope_zero hz]
  simpa only [one_mul, id_eq] using ((hasDerivAt_id z).mul hz'.differentiableAt.hasDerivAt).deriv

/-- Analytic Euler divisibility. All vanishing factors follow from the
actual differential identity; no desired Taylor jet is a premise. -/
theorem euler_factor (n lam : ℕ) (hlam : 0<lam) {f h : ℂ→ℂ}
    (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0)
    (he : (fun z => z*deriv f z+(lam:ℂ)*f z)=ᶠ[𝓝 (0:ℂ)] (fun z => z^n*h z)) :
    ∃ u : ℂ→ℂ, AnalyticAt ℂ u 0 ∧
      f=ᶠ[𝓝 (0:ℂ)] (fun z => z^n*u z) ∧
      (fun z => z*deriv u z+((lam+n:ℕ):ℂ)*u z)=ᶠ[𝓝 (0:ℂ)] h := by
  induction n generalizing lam f with
  | zero =>
    refine ⟨f,hf,?_,?_⟩
    · simp
    · simpa only [pow_zero,one_mul,Nat.add_zero] using he
  | succ n ih =>
    have he0 := he.eq_of_nhds
    have hl : (lam:ℂ)≠0 := by exact_mod_cast hlam.ne'
    have hf0 : f 0=0 := by
      have hmul : (lam:ℂ)*f 0=0 := by simpa using he0
      exact (mul_eq_zero.mp hmul).resolve_left hl
    let g := dslope f 0
    have hg : AnalyticAt ℂ g 0 := analytic_dslope_zero hf
    have hfg : f=fun z => z*g z := factor_dslope_zero hf0
    have hd := deriv_factor_dslope hf hf0
    have hp : (fun z => z*deriv g z+((lam+1:ℕ):ℂ)*g z)=ᶠ[𝓝[≠] (0:ℂ)]
        (fun z => z^n*h z) := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,
        hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hE hD hz
      change z≠0 at hz
      change deriv f z=g z+z*deriv g z at hD
      rw [hD,hfg] at hE
      apply mul_left_cancel₀ hz
      push_cast
      simp only [pow_succ] at hE
      linear_combination hE
    have hL : AnalyticAt ℂ (fun z => z*deriv g z+((lam+1:ℕ):ℂ)*g z) 0 :=
      (analyticAt_id.mul hg.deriv).add (analyticAt_const.mul hg)
    have hR : AnalyticAt ℂ (fun z => z^n*h z) 0 := (analyticAt_id.pow n).mul hh
    have hnew := (hL.frequently_eq_iff_eventually_eq hR).mp hp.frequently
    obtain ⟨u,hu,hgu,hue⟩ := ih (lam+1) (by omega) hg hnew
    refine ⟨u,hu,?_,?_⟩
    · filter_upwards [hgu] with z hz
      rw [hfg]
      change z*g z=z^(n+1)*u z
      rw [hz,pow_succ]
      ring
    · simpa only [Nat.add_assoc,Nat.add_comm 1 n] using hue

theorem euler_unit_jet (lam : ℕ) (hlam : 0<lam) {u h : ℂ→ℂ}
    (hu : AnalyticAt ℂ u 0) (hh : AnalyticAt ℂ h 0)
    (he : (fun z => z*deriv u z+(lam:ℂ)*u z)=ᶠ[𝓝 (0:ℂ)] h) :
    u 0=h 0/(lam:ℂ) ∧ deriv u 0=deriv h 0/((lam+1:ℕ):ℂ) := by
  have h0 := he.eq_of_nhds
  have hl : (lam:ℂ)≠0 := by exact_mod_cast hlam.ne'
  have hl1 : ((lam+1:ℕ):ℂ)≠0 := by exact_mod_cast (by omega : lam+1≠0)
  have hd : HasDerivAt (fun z : ℂ => z*deriv u z+(lam:ℂ)*u z)
      (((lam+1:ℕ):ℂ)*deriv u 0) 0 := by
    convert ((hasDerivAt_id (0:ℂ)).mul hu.deriv.differentiableAt.hasDerivAt).add
      (hu.differentiableAt.hasDerivAt.const_mul (lam:ℂ)) using 1
    simp
    ring
  have hd' := (hd.congr_of_eventuallyEq he.symm).unique hh.differentiableAt.hasDerivAt
  refine ⟨(eq_div_iff hl).mpr ?_,(eq_div_iff hl1).mpr ?_⟩
  · simpa only [zero_mul,zero_add,mul_comm] using h0
  · simpa only [mul_comm] using hd'

theorem primitive_factor (n : ℕ) {q h : ℂ→ℂ}
    (hq : AnalyticAt ℂ q 0) (hh : AnalyticAt ℂ h 0) (hq0 : q 0=0)
    (he : deriv q=ᶠ[𝓝 (0:ℂ)] fun z => z^n*h z) :
    ∃ u : ℂ→ℂ, AnalyticAt ℂ u 0 ∧
      q=ᶠ[𝓝 (0:ℂ)] (fun z => z^(n+1)*u z) ∧
      u 0=h 0/((n+1:ℕ):ℂ) ∧ deriv u 0=deriv h 0/((n+2:ℕ):ℂ) := by
  have hg := analytic_dslope_zero hq
  have hd := deriv_factor_dslope hq hq0
  have hE : (fun z => z*deriv (dslope q 0) z+(1:ℂ)*dslope q 0 z)=ᶠ[𝓝 (0:ℂ)]
      (fun z => z^n*h z) := by
    filter_upwards [he,hd] with z hq' hd'
    rw [←hq',hd']
    ring
  obtain ⟨u,hu,hgu,hue⟩ := euler_factor n 1 (by norm_num) hg hh (by simpa using hE)
  obtain ⟨h0,h1⟩ := euler_unit_jet (1+n) (by omega) hu hh hue
  refine ⟨u,hu,?_,?_,?_⟩
  · filter_upwards [hgu] with z hz
    rw [factor_dslope_zero hq0]
    change z*dslope q 0 z=z^(n+1)*u z
    rw [hz,pow_succ]
    ring
  · simpa only [Nat.add_comm 1 n] using h0
  · simpa only [Nat.add_assoc,Nat.add_comm 1 n] using h1

end RWZ.SphericalVolterraPrimitive
