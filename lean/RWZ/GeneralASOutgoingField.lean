import RWZ.GeneralASOutgoingEnvelope
import RWZ.SpecialFrequencyCOVertical
import RWZ.SpecialFrequencyCHBasis

namespace RWZ
open Set Filter Polynomial
open scoped Topology

noncomputable def asOutgoingU (ell : ℕ) (X : ℂ) : ℂ :=
  Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*X)*
    asOutgoingR (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹
noncomputable def asOutgoingUPrime (ell : ℕ) (X : ℂ) : ℂ :=
  Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*X)*
    ((darbouxGamma (multipoleL ell):ℂ)*asOutgoingR (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹+
    asOutgoingS (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹)
noncomputable def asOutgoingUSecond (ell : ℕ) (X : ℂ) : ℂ :=
  Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*X)*
    ((darbouxGamma (multipoleL ell):ℂ)^2*asOutgoingR (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹+
    2*(darbouxGamma (multipoleL ell):ℂ)*asOutgoingS (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹+
    asOutgoingT (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹)

theorem as_outgoing_u_derivative (ell : ℕ) {X : ℂ} (hX : 0<X.re) :
    HasDerivAt (asOutgoingU ell) (asOutgoingUPrime ell X) X := by
  have hi := co_inverse_derivatives hX
  have hr := as_outgoing_envelope_derivative (multipoleL ell-2) (removableASIndex ell)
    hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (darbouxGamma (multipoleL ell):ℂ)).cexp
  convert he.mul hr using 1
  dsimp [asOutgoingUPrime]
  ring

theorem as_outgoing_u_prime_derivative (ell : ℕ) {X : ℂ} (hX : 0<X.re) :
    HasDerivAt (asOutgoingUPrime ell) (asOutgoingUSecond ell X) X := by
  have hi := co_inverse_derivatives hX
  have hr := as_outgoing_envelope_derivative (multipoleL ell-2) (removableASIndex ell)
    hi.1 hi.2 rfl rfl
  have hs := as_outgoing_envelope_second (multipoleL ell-2) (removableASIndex ell)
    hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (darbouxGamma (multipoleL ell):ℂ)).cexp
  convert he.mul ((hr.const_mul (darbouxGamma (multipoleL ell):ℂ)).add hs) using 1
  dsimp [asOutgoingUSecond]
  ring

theorem as_outgoing_r_continuous (b : ℝ) (N : ℕ) :
    Continuous (fun uv : ℂ × ℂ => asOutgoingR b N uv.1 uv.2) := by
  unfold asOutgoingR
  fun_prop
theorem as_outgoing_s_continuous (b : ℝ) (N : ℕ) :
    Continuous (fun uv : ℂ × ℂ => asOutgoingS b N uv.1 uv.2) := by
  unfold asOutgoingS
  fun_prop

theorem as_outgoing_vertical_envelope_units (ell : ℕ) (hell : 2≤ell)
    {h σ : ℝ} (hh : 0<h) (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun t => asOutgoingR (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho (exteriorRayPoint h 0 σ t))⁻¹
      (exteriorComplexRho (exteriorRayPoint h 0 σ t)-1)⁻¹) atTop (𝓝 1) ∧
    Tendsto (fun t => asOutgoingS (multipoleL ell-2) (removableASIndex ell)
      (exteriorComplexRho (exteriorRayPoint h 0 σ t))⁻¹
      (exteriorComplexRho (exteriorRayPoint h 0 σ t)-1)⁻¹) atTop (𝓝 0) := by
  have hi := co_vertical_inverse_zero hh hσ
  have hp := hi.1.prodMk_nhds hi.2
  constructor
  · have hz := as_outgoing_r_zero (b := multipoleL ell-2)
      (by have := multipole_L_bound ell hell; linarith) _ (as_actual_index_ge_two ell hell)
    simpa only [Function.comp_def,hz] using
      ((as_outgoing_r_continuous (multipoleL ell-2) (removableASIndex ell)).tendsto (0,0)).comp hp
  · simpa only [Function.comp_def,as_outgoing_s_zero] using
      ((as_outgoing_s_continuous (multipoleL ell-2) (removableASIndex ell)).tendsto (0,0)).comp hp

theorem as_outgoing_vertical_unit_rows (ell : ℕ) (hell : 2≤ell)
    {h σ : ℝ} (hh : 0<h) (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun t => asOutgoingU ell (exteriorRayPoint h 0 σ t)/
      Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*exteriorRayPoint h 0 σ t)) atTop (𝓝 1) ∧
    Tendsto (fun t => asOutgoingUPrime ell (exteriorRayPoint h 0 σ t)/
      ((darbouxGamma (multipoleL ell):ℂ)*
        Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*exteriorRayPoint h 0 σ t))) atTop (𝓝 1) := by
  have hu := as_outgoing_vertical_envelope_units ell hell hh hσ
  have hg : (darbouxGamma (multipoleL ell):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (special_gamma_positive (multipole_L_bound ell hell)).ne'
  constructor
  · convert hu.1 using 1
    funext t
    dsimp [asOutgoingU]
    field_simp
  · have ht := hu.1.add (hu.2.div_const (darbouxGamma (multipoleL ell):ℂ))
    simp only [zero_div,add_zero] at ht
    convert ht using 1
    funext t
    dsimp [asOutgoingUPrime]
    field_simp [hg,Complex.exp_ne_zero]
    <;> ring

end RWZ
