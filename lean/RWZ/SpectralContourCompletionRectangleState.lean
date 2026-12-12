import RWZ.SpectralContourCompletionRectangleHorizon

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory
open scoped Topology

/-- The actual horizon state on the full rectangular outer frequency
boundary, including Re(s)=0. A single mode constant works at every real
spatial point. No circle state estimate is applied off its circle. -/
theorem rectangle_horizon_state (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ (C A : ℝ),0<C ∧ 1≤A ∧ ∀ (n : ℕ) (s : ℂ),RectangleFrequency n s →
      A≤goodRadius n → ∀ X : ℝ,
      ‖horizonFloquetCanonicalState p ell hell s s X‖≤C*Real.exp (|s.re| * |X|) := by
  obtain ⟨K,hK,hcollar⟩ := rectangle_horizon_collar p ell hell
  let Q := potentialMass (physicalPotential p ell)
  let A := max (max 1 (4*Q)) (Real.log 2/(4*Real.pi))
  let D := horizonStateTransportZeroConstant K
  let B := jostCircleHorizonUpperConstant Q
  have hQ : 0≤Q := integral_nonneg (fun x => abs_nonneg _)
  have hD : 0<D := horizon_state_transport_zero_constant_positive K
  have hB : 0<B := by dsimp [B,jostCircleHorizonUpperConstant];positivity
  have hA1 : 1≤A := (le_max_left 1 (4*Q)).trans (le_max_left _ _)
  refine ⟨D+B,A,by linarith,hA1,?_⟩
  intro n s hrect hAn X
  have hn := rectangle_frequency_norm n hrect
  have hAs : A≤‖s‖ := hAn.trans hn
  have hR : 1≤‖s‖ := hA1.trans hAs
  have hQn : 4*Q≤‖s‖ := ((le_max_right 1 (4*Q)).trans (le_max_left _ _)).trans hAs
  by_cases hre : s.re<0
  · have hs0 := rectangle_frequency_nonzero n hrect
    have ht := horizon_state_transport_physical_norm p ell hell s hs0 (-1/‖s‖) X
    have hg := horizon_state_transport_collar_geometry s hs0 Q hQ hQn X
    have hc := hcollar n s hrect hre ((le_max_left _ _).trans hAs)
      ((le_max_right _ _).trans hAn)
    have hfinite : ‖horizonFloquetCanonicalState p ell hell s s X‖≤D*Real.exp (|s.re| * |X|) := by
      apply ht.trans
      calc
        _≤(sqrt 2*horizonStateBoundsConstant K)*Real.exp (|s.re| * |X|+9/8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc (sqrt_nonneg _))
            (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
            (mul_nonneg (sqrt_nonneg _) (horizon_state_bounds_constant_positive K).le)
        _=_ := by dsimp [D,horizonStateTransportZeroConstant];rw [Real.exp_add];ring
    exact hfinite.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have hc := jost_circle_bounds_closed_horizon p ell hell s (le_of_not_gt hre) hR X
    have he := jost_circle_bounds_exponential_geometry s X
    exact hc.trans ((mul_le_mul_of_nonneg_left he hB.le).trans
      (mul_le_mul_of_nonneg_right (by linarith : B≤D+B) (Real.exp_pos _).le))

end RWZ.SpectralContourCompletion
