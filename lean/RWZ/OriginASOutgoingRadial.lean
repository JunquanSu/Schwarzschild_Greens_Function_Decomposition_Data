import RWZ.OriginASOutgoingFinite
import RWZ.OriginASJetFrequency
import Mathlib.Analysis.Analytic.Polynomial

namespace RWZ
open Real Complex Set Filter Metric Polynomial
open scoped Topology

/-- Exact nonnegative integral exponent, not a principal-log choice. -/
def originASOutgoingExponent (ell : ℕ) : ℕ := 4*(ell+2).choose 4
noncomputable def originASOutgoingPolynomial (ell : ℕ) : ℂ[X] :=
  (asOutgoingK (multipoleL ell-2) (removableASIndex ell)).map Complex.ofRealHom

/-- The numerator of the meromorphic radial continuation of the SAME
finite AS wave. Its only possible finite pole is at rho=1. -/
noncomputable def originASOutgoingNumerator (ell : ℕ) (ρ : ℂ) : ℂ :=
  (((removableASIndex ell:ℝ)*(multipoleL ell-2)^2:ℝ):ℂ)*
    Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*ρ)*
      (originASOutgoingPolynomial ell).eval (ρ-1)/(ρ-1)^originASOutgoingExponent ell
noncomputable def originASOutgoingRadial (ell : ℕ) (ρ : ℂ) : ℂ :=
  originASOutgoingNumerator ell ρ/ρ
noncomputable def originASOutgoingXRow (ell : ℕ) (ρ : ℂ) : ℂ :=
  (ρ-1)/ρ*deriv (originASOutgoingRadial ell) ρ

theorem origin_as_outgoing_exponent (ell : ℕ) :
    (originASOutgoingExponent ell:ℝ)=darbouxGamma (multipoleL ell) := by
  have h := removable_as_index_frequency ell
  dsimp [originASOutgoingExponent,removableASIndex] at h ⊢
  push_cast at h ⊢
  linarith

theorem origin_as_outgoing_double_exponent (ell : ℕ) :
    removableASIndex ell=2*originASOutgoingExponent ell := by
  simp only [removableASIndex,originASOutgoingExponent]
  omega

theorem origin_as_outgoing_exponent_even (ell : ℕ) : Even (originASOutgoingExponent ell) := by
  refine ⟨2*(ell+2).choose 4,?_⟩
  dsimp [originASOutgoingExponent]
  omega

theorem origin_as_outgoing_numerator_analytic (ell : ℕ) {ρ : ℂ} (hρ : ρ≠1) :
    AnalyticAt ℂ (originASOutgoingNumerator ell) ρ := by
  have hP : AnalyticAt ℂ (fun z : ℂ => (originASOutgoingPolynomial ell).eval (z-1)) ρ :=
    ((originASOutgoingPolynomial ell).differentiable.analyticAt (ρ-1)).comp (f:=fun z : ℂ => z-1)
      (analyticAt_id.sub analyticAt_const)
  have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*z)) ρ :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hd : AnalyticAt ℂ (fun z : ℂ => (z-1)^originASOutgoingExponent ell) ρ :=
    (analyticAt_id.sub analyticAt_const).pow _
  exact ((analyticAt_const.mul he).mul hP).div hd (pow_ne_zero _ (sub_ne_zero.mpr hρ))

theorem origin_as_outgoing_numerator_zero (ell : ℕ) (hell : 2≤ell) :
    originASOutgoingNumerator ell 0=
      (((3*(removableASIndex ell:ℝ)*(multipoleL ell-2)*
        asOmega (multipoleL ell) (removableASIndex ell) 0:ℝ):ℂ)) := by
  have hb : 0<multipoleL ell-2 := by have := multipole_L_bound ell hell; linarith
  have hp : (-1:ℂ)^originASOutgoingExponent ell=1 := by
    simpa using (origin_as_outgoing_exponent_even ell).neg_pow (1:ℂ)
  have hc : (originASOutgoingPolynomial ell).eval (-1)=
      Complex.ofReal ((asOutgoingK (multipoleL ell-2) (removableASIndex ell)).eval (-1)) := by
    change eval (-1) (map Complex.ofRealHom _) = _
    rw [eval_map]
    simpa only [map_neg,map_one] using
      (eval₂_at_apply Complex.ofRealHom (-1:ℝ) (p:=asOutgoingK (multipoleL ell-2) (removableASIndex ell)))
  simp only [originASOutgoingNumerator,mul_zero,Complex.exp_zero,mul_one,zero_sub,hp,div_one,hc]
  rw [origin_as_outgoing_k_zero_formula hb _ (as_actual_index_ge_two ell hell) (as_actual_index_even ell),
    origin_as_actual_omega_zero_formula ell hell]
  have hbC : (multipoleL ell:ℂ)-2≠0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp [hbC]
  ring

theorem origin_as_outgoing_numerator_zero_nonzero (ell : ℕ) (hell : 2≤ell) :
    originASOutgoingNumerator ell 0≠0 := by
  rw [origin_as_outgoing_numerator_zero ell hell]
  apply Complex.ofReal_ne_zero.mpr
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast (removable_as_index_positive ell hell).ne'))
    (by have := multipole_L_bound ell hell; linarith))
    (origin_as_actual_omega_zero_nonzero ell hell)

/-- Actual Laurent leading coefficient of the explicit radial wave. -/
theorem origin_as_outgoing_origin_value (ell : ℕ) :
    Tendsto (fun ρ => ρ*originASOutgoingRadial ell ρ) (𝓝[≠] 0)
      (𝓝 (originASOutgoingNumerator ell 0)) := by
  have ht := (origin_as_outgoing_numerator_analytic ell (ρ:=0) (by norm_num)).continuousAt.tendsto
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  change _ = ρ*(originASOutgoingNumerator ell ρ/ρ)
  field_simp [show ρ≠0 from hρ]

end RWZ
