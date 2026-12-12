import RWZ.SpectralContourRefinementRightOriginShapeAngles

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open SpectralContourRefinement.RightMixed
open scoped Topology Interval

/-- Literal left-to-right UPPER origin arc: pi DOWN to zero. Each bank
retains its own endpoint value at i*epsilon; no across-cut value is chosen. -/
noncomputable def upperCircularOrigin (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε : ℝ) : ℂ :=
  (∫θ in (Real.pi)..(Real.pi/2),circleDensity (upperReflected p ell hell (-1) T X Y) ε θ)+
  (∫θ in (Real.pi/2)..((0:ℝ)),circleDensity (upperReflected p ell hell 1 T X Y) ε θ)

/-- Literal left-to-right LOWER origin arc: -pi UP to zero, with the
actual DIRECT field on the two respective banks. -/
noncomputable def lowerCircularOrigin (p : Parity) (ell : ℕ) (T X Y ε : ℝ) : ℂ :=
  (∫θ in (-Real.pi)..(-Real.pi/2),circleDensity (RightJost.directFrequencyIntegrand p ell (-1) T X Y) ε θ)+
  (∫θ in (-Real.pi/2)..((0:ℝ)),circleDensity (RightJost.directFrequencyIntegrand p ell 1 T X Y) ε θ)

noncomputable def circularMixedOrigin (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε : ℝ) : ℂ :=upperCircularOrigin p ell hell T X Y ε+lowerCircularOrigin p ell T X Y ε

/-- ACTUAL coefficient-defined reflected branch on the literal upper
circle has exactly the rectangular origin integral, not merely the same
endpoints or an assumed homotopy. All four true arc L1 statements follow. -/
theorem actual_upper_circle_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ε X Y : ℝ} (hε : 0<ε) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (circleDensity (upperReflected p ell hell (-1) T X Y) ε) volume Real.pi (Real.pi/2) ∧
    IntervalIntegrable (circleDensity (upperReflected p ell hell 1 T X Y) ε) volume (Real.pi/2) 0 ∧
    upperCircularOrigin p ell hell T X Y ε=
      originUpperBank (upperReflected p ell hell 1 T X Y) 1 ε+
      originUpperBank (upperReflected p ell hell (-1) T X Y) (-1) ε := by
  have hp:=upper_right_arc hε
    (actual_reflected_closed p ell hell (Or.inl rfl) hε hX hY T)
    (actual_reflected_open p ell hell (Or.inl rfl) hX hY T)
  have hm:=upper_left_arc hε
    (actual_reflected_closed p ell hell (Or.inr rfl) hε hX hY T)
    (actual_reflected_open p ell hell (Or.inr rfl) hX hY T)
  refine ⟨hm.1.symm,hp.1.symm,?_⟩
  unfold upperCircularOrigin
  rw [intervalIntegral.integral_symm (f:=circleDensity (upperReflected p ell hell (-1) T X Y) ε) (Real.pi/2) Real.pi,
    intervalIntegral.integral_symm (f:=circleDensity (upperReflected p ell hell 1 T X Y) ε) 0 (Real.pi/2),hm.2,hp.2,
    (actual_upper_quarter_rectangle p ell hell (Or.inl rfl) hε hX hY T).2,
    (actual_upper_quarter_rectangle p ell hell (Or.inr rfl) hε hX hY T).2]
  norm_num
  ring

theorem actual_lower_circle_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ε X Y : ℝ} (hε : 0<ε) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (circleDensity (RightJost.directFrequencyIntegrand p ell (-1) T X Y) ε) volume (-Real.pi) (-Real.pi/2) ∧
    IntervalIntegrable (circleDensity (RightJost.directFrequencyIntegrand p ell 1 T X Y) ε) volume (-Real.pi/2) 0 ∧
    lowerCircularOrigin p ell T X Y ε=
      originLowerBank (RightJost.directFrequencyIntegrand p ell 1 T X Y) 1 ε+
      originLowerBank (RightJost.directFrequencyIntegrand p ell (-1) T X Y) (-1) ε := by
  have hm:=lower_left_arc hε
    (actual_direct_closed p ell hell (Or.inr rfl) hε hX hY T)
    (actual_direct_open p ell hell (Or.inr rfl) hX hY T)
  have hp:=lower_right_arc hε
    (actual_direct_closed p ell hell (Or.inl rfl) hε hX hY T)
    (actual_direct_open p ell hell (Or.inl rfl) hX hY T)
  refine ⟨hm.1,hp.1,?_⟩
  unfold lowerCircularOrigin
  rw [hm.2,hp.2,
    (actual_lower_quarter_rectangle p ell hell (Or.inl rfl) hε hX hY T).2,
    (actual_lower_quarter_rectangle p ell hell (Or.inr rfl) hε hX hY T).2]
  norm_num
  ring

/-- Genuine ONE-epsilon circle/rectangle equality for the ACTUAL right
mixed origin. It neither discards the branch arcs nor assigns their
separate zero limits. -/
theorem actual_mixed_circle_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ε X Y : ℝ} (hε : 0<ε) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    circularMixedOrigin p ell hell T X Y ε=mixedOrigin p ell hell T X Y ε := by
  rw [circularMixedOrigin,(actual_upper_circle_rectangle p ell hell hε hX hY T).2.2,
    (actual_lower_circle_rectangle p ell hell hε hX hY T).2.2]
  unfold mixedOrigin
  ring

end RWZ.SpectralContourRefinement.RightOriginShape
