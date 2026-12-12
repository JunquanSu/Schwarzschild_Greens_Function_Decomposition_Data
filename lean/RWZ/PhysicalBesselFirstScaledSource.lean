import RWZ.PhysicalBesselFirstScaledPhase

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Source V2, including the actual upper-origin i phase and frequency factor. -/
theorem physical_bessel_first_scaled_source (ell : ℕ) :
    ∃ B ξ : ℝ, 0 < B ∧ 0 < ξ ∧ ∀ ν : ℝ, 0 < ν → ∀ s : ℂ,
      0 < s.re → ‖s‖ < ξ^2*ν/2 →
      (ν*sqrt ν*sqrt ‖s‖)*
        ‖exteriorPotential .axial ell ((π:ℂ)*Complex.I+s/(ν:ℂ))/(ν:ℂ)^2-3/(4*s^2)-
          Complex.I*((1-(multipoleL ell:ℂ))/(2*(sqrt 2:ℂ)))/(sqrt ν:ℂ)/(besselSecondSqrt s)^3‖ ≤ B := by
  obtain ⟨B,ξ,hB,hξ,hbound⟩ := physical_bessel_first_scaled_exterior ell
  refine ⟨B,ξ,hB,hξ,?_⟩
  intro ν hν s hs hcut
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hb := hbound ν hν s hs hcut
  rwa [physical_bessel_first_term_source_phase (multipoleL ell) ν s hν hs0] at hb

end RWZ
