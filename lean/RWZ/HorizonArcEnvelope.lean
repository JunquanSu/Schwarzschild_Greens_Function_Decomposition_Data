import RWZ.HorizonArcPhysical

namespace RWZ
open Real Filter Set
open scoped Topology

noncomputable def horizonArcEnvelope (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (X : ℝ) : ℂ :=
  canonicalHorizon (horizonArcExpansion p ell hell) s X/Complex.exp (s*(X:ℂ))

noncomputable def horizonArcEuler (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (X : ℝ) : ℂ :=
  deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/Complex.exp (s*(X:ℂ))-
    s*horizonArcEnvelope p ell hell s X

theorem horizon_arc_envelope_series (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : HorizonNonresonant s) (X : ℝ) (hX : X < 0) :
    horizonArcEnvelope p ell hell s X =
      physicalFrobeniusEulerSum (horizonArcExpansion p ell hell).w s 0 (-Complex.exp (X:ℂ)) := by
  unfold horizonArcEnvelope
  rw [horizon_arc_physical_series p ell hell s hs X hX]
  unfold physicalFrobeniusHorizon
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

theorem horizon_arc_euler_series (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : HorizonNonresonant s) (X : ℝ) (hX : X < 0) :
    horizonArcEuler p ell hell s X =
      physicalFrobeniusEulerSum (horizonArcExpansion p ell hell).w s 1 (-Complex.exp (X:ℂ)) := by
  obtain ⟨C,R,b,hC,hR,hdom,hb,hw,hcoeff⟩ := horizon_arc_physical_majorant p ell hell X hX
  have hz : R*‖-Complex.exp (X:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using hdom
  have hd := (physical_frobenius_horizon_derivative (horizonArcExpansion p ell hell).w s X
    hC hR hw hz).comp_ofReal
  have he : canonicalHorizon (horizonArcExpansion p ell hell) s =ᶠ[𝓝 X]
      (fun Y : ℝ => physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w s Y) := by
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact horizon_arc_physical_series p ell hell s hs Y hY
  unfold horizonArcEuler
  rw [he.deriv_eq,hd.deriv,horizon_arc_envelope_series p ell hell s hs X hX]
  unfold physicalFrobeniusHorizonState
  field_simp [Complex.exp_ne_zero]
  <;> ring

/-- Actual full-state inverse-frequency bounds on all shifted circles.
The constants depend only on the fixed physical mode and the left point.
No coefficient bound or envelope estimate is an input. -/
theorem horizon_arc_physical_envelope (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : X < 0) :
    ∃ B K0 K1 : ℝ, 0 < B ∧ 0 ≤ K0 ∧ 0 ≤ K1 ∧
      ∀ j : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius j →
        ‖horizonArcEnvelope p ell hell s X‖ ≤ B ∧
        ‖horizonArcEnvelope p ell hell s X-1‖ ≤ K0/goodRadius j ∧
        ‖horizonArcEuler p ell hell s X‖ ≤ K1/goodRadius j := by
  obtain ⟨C,R,b,hC,hR,hdom,hb,hw,hcoeff⟩ := horizon_arc_physical_majorant p ell hell X hX
  let q := R*exp X
  have hq : 0 < 1-q := by dsimp [q]; linarith
  refine ⟨1/(1-q)^(b+1),((b:ℝ)+1)/(1-q)^(b+2),
    (((b:ℝ)+1)*((b:ℝ)+2))/(1-q)^(b+3),by positivity,by positivity,by positivity,?_⟩
  intro j s hs
  have hnon := (horizon_arc_circle_nonresonant j s hs).1
  rw [horizon_arc_envelope_series p ell hell s hnon X hX,
    horizon_arc_euler_series p ell hell s hnon X hX]
  have hz : R*‖-Complex.exp (X:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using hdom
  have hcl := fun m (hm : 0 < m) => horizon_arc_circle_clearance j s hs m
  refine ⟨?_,?_,?_⟩
  · simpa only [q,norm_neg,Complex.norm_exp,Complex.ofReal_re] using
      horizon_arc_envelope_bound _ s hC.le hR hw hcl b hb hz
  · apply (le_div_iff₀ (good_radius_positive j)).mpr
    have hh := horizon_arc_envelope_frequency _ s hC hR hw hcl b hb hz
    simpa only [q,hs,norm_neg,Complex.norm_exp,Complex.ofReal_re,mul_comm] using hh
  · apply (le_div_iff₀ (good_radius_positive j)).mpr
    have hh := horizon_arc_euler_frequency _ s hC.le hR hw hcl b hb hz
    simpa only [q,hs,norm_neg,Complex.norm_exp,Complex.ofReal_re,mul_comm] using hh

end RWZ
