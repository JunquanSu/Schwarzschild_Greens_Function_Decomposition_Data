import RWZ.HorizonArcEnvelope
import RWZ.Arc

namespace RWZ
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def horizonArcLowerK (j : ℕ) (θ : ℝ) : ℂ :=
  (goodRadius j:ℂ)*Complex.exp (-Complex.I*(θ:ℂ))

noncomputable def horizonArcLowerS (j : ℕ) (θ : ℝ) : ℂ := -Complex.I*horizonArcLowerK j θ

theorem horizon_arc_lower_norm (j : ℕ) (θ : ℝ) : ‖horizonArcLowerS j θ‖ = goodRadius j := by
  simp [horizonArcLowerS,horizonArcLowerK,norm_mul,Complex.norm_exp,
    abs_of_pos (good_radius_positive j)]

theorem horizon_arc_lower_real (j : ℕ) (θ : ℝ) :
    (horizonArcLowerS j θ).re = -goodRadius j*sin θ := by
  simp [horizonArcLowerS,horizonArcLowerK,Complex.mul_re,Complex.mul_im,
    Complex.exp_re,Complex.exp_im]

theorem horizon_arc_lower_continuous (j : ℕ) : Continuous (horizonArcLowerS j) := by
  unfold horizonArcLowerS horizonArcLowerK
  fun_prop

/-- The actual clockwise contour tangent dk/dtheta=s=-ik. -/
theorem horizon_arc_lower_tangent (j : ℕ) (θ : ℝ) :
    HasDerivAt (horizonArcLowerK j) (horizonArcLowerS j θ) θ := by
  have h := (((hasDerivAt_id θ).ofReal_comp.const_mul (-Complex.I)).cexp).const_mul (goodRadius j:ℂ)
  convert h using 1
  simp only [horizonArcLowerS,horizonArcLowerK,id_eq,Complex.ofReal_one]
  ring

/-- Uniform summation along the actual complete circle proves continuity,
including real endcaps. No angular integrability premise is assumed. -/
theorem horizon_arc_envelope_loop_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : X < 0) (j : ℕ) (f : ℝ → ℂ) (hc : Continuous f)
    (hn : ∀ θ, ‖f θ‖ = goodRadius j) :
    Continuous (fun θ => horizonArcEnvelope p ell hell (f θ) X) := by
  obtain ⟨C,R,b,hC,hR,hdom,hb,hw,hcoeff⟩ := horizon_arc_physical_majorant p ell hell X hX
  let z : ℂ := -Complex.exp (X:ℂ)
  have hz : R*‖z‖ < 1 := by simpa [z,Complex.norm_exp] using hdom
  have hg := (horizon_arc_binomial_sum b (by positivity) hz).summable
  have hh : Continuous (fun θ => ∑' m : ℕ,
      physicalFrobeniusCoeff (horizonArcExpansion p ell hell).w (f θ) m*z^m) := by
    refine continuous_tsum ?_ hg ?_
    · intro m
      apply continuous_iff_continuousAt.mpr
      intro θ
      have ha := physical_frobenius_coeff_analytic (horizonArcExpansion p ell hell).w m (f θ)
        (fun n hn' _ => (horizon_arc_circle_nonresonant j (f θ) (hn θ)).1 n hn')
      exact (ha.continuousAt.comp hc.continuousAt).mul_const (z^m)
    · intro m θ
      rw [norm_mul,norm_pow]
      calc
        _ ≤ (R^m*((m+b).choose b:ℝ))*‖z‖^m :=
          mul_le_mul_of_nonneg_right (hcoeff j (f θ) (hn θ) m) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  convert hh using 1
  funext θ
  rw [horizon_arc_envelope_series p ell hell (f θ)
    (horizon_arc_circle_nonresonant j (f θ) (hn θ)).1 X hX]
  simp only [physicalFrobeniusEulerSum,pow_zero,one_mul,z]

noncomputable def horizonArcDirectDensity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (horizonArcLowerS j θ*(T:ℂ))*
    horizonDirectSplit (horizonArcExpansion p ell hell) (horizonArcLowerS j θ) X Y*
    horizonArcLowerS j θ

/-- The direct split is normalized by the ACTUAL exact basis W=-2s. -/
theorem horizon_arc_direct_actual_wronskian (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (θ X : ℝ) :
    horizonBasisWronskian (horizonArcExpansion p ell hell) (horizonArcLowerS j θ) X =
      -2*horizonArcLowerS j θ := by
  have hn := horizon_arc_lower_norm j θ
  have hs := horizon_arc_circle_nonresonant j _ hn
  exact horizon_basis_wronskian _ _ X (horizon_arc_circle_nonzero j _ hn) hs.1 hs.2

theorem horizon_arc_radial_factor (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (X : ℝ) :
    canonicalHorizon (horizonArcExpansion p ell hell) s X =
      Complex.exp (s*(X:ℂ))*horizonArcEnvelope p ell hell s X := by
  unfold horizonArcEnvelope
  field_simp [Complex.exp_ne_zero]

/-- Exact Fourier cancellation leaves the distance |X-Y|, not |X|+|Y|. -/
theorem horizon_arc_direct_density_factor (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) :
    horizonArcDirectDensity p ell hell j T X Y θ =
      -(1/2:ℂ)*Complex.exp (horizonArcLowerS j θ*((T-|X-Y|):ℝ))*
        horizonArcEnvelope p ell hell (horizonArcLowerS j θ) (min X Y)*
        horizonArcEnvelope p ell hell (-horizonArcLowerS j θ) (max X Y) := by
  let s := horizonArcLowerS j θ
  have hs : s ≠ 0 := horizon_arc_circle_nonzero j s (horizon_arc_lower_norm j θ)
  have hexp : Complex.exp (s*(T:ℂ))*Complex.exp (s*(min X Y:ℝ))*
      Complex.exp ((-s)*(max X Y:ℝ)) = Complex.exp (s*((T-|X-Y|):ℝ)) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    have hh := max_sub_min_eq_abs' X Y
    have hreal : T+min X Y-max X Y = T-|X-Y| := by linarith
    have hc := congrArg Complex.ofReal hreal
    push_cast at hc
    push_cast
    linear_combination s*hc
  unfold horizonArcDirectDensity horizonDirectSplit
  rw [horizon_arc_radial_factor p ell hell s (min X Y),
    horizon_arc_radial_factor p ell hell (-s) (max X Y)]
  change _ = -(1/2:ℂ)*Complex.exp (s*((T-|X-Y|):ℝ))*
    horizonArcEnvelope p ell hell s (min X Y)*horizonArcEnvelope p ell hell (-s) (max X Y)
  rw [← hexp]
  dsimp only [s] at hs ⊢
  field_simp [hs]
  <;> ring

end RWZ
