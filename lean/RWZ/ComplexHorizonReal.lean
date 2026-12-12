import RWZ.ComplexHorizonClassical
import RWZ.ComplexHorizonStateAnalytic

namespace RWZ
open MeasureTheory Filter
open scoped Topology

/-- The constructed complex family agrees with the earlier real physical
family at nu=2s, by its actual ODE and both horizon boundary conditions. -/
theorem complex_horizon_real_jost {s : ℝ} {V : ℝ → ℝ}
    (hs : 0 < s) (hV : Integrable V) (hVc : Continuous V)
    (hpos : ∀ X, 0 ≤ V X) (hsmall : potentialMass V < s) :
    complexHorizonIN V (s:ℂ) = fun X => (horizonIN V (2*s) X:ℂ) := by
  have h2s : 0 < 2*s := by linarith
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun X => abs_nonneg _)
  have hsmall2 : potentialMass V < 2*s := by linarith
  let f : ℝ → ℂ := fun X => (horizonIN V (2*s) X:ℂ)
  have hfd' (X : ℝ) : HasDerivAt f ((deriv (horizonIN V (2*s)) X:ℝ):ℂ) X := by
    have hd := horizon_in_derivative h2s hV hpos hsmall2 hVc X
    rw [←hd.deriv] at hd
    exact hd.ofReal_comp
  have hder : deriv f = fun X => ((deriv (horizonIN V (2*s)) X:ℝ):ℂ) :=
    funext (fun X => (hfd' X).deriv)
  have hfdd (X : ℝ) : HasDerivAt (deriv f) (((s:ℂ)^2+(V X:ℂ))*f X) X := by
    rw [hder]
    convert (horizon_in_second_derivative h2s hV hpos hsmall2 hVc X).ofReal_comp using 1
    dsimp [f]
    push_cast
    ring
  have he (X : ℝ) : Complex.exp ((s:ℂ)*(X:ℂ)) = (Real.exp ((2*s)*X/2):ℂ) := by
    rw [show (s:ℂ)*(X:ℂ) = ((s*X:ℝ):ℂ) by push_cast; rfl,←Complex.ofReal_exp]
    congr 2
    ring
  have hfunit : Tendsto (fun X => f X/Complex.exp ((s:ℂ)*(X:ℂ))) atBot (𝓝 1) := by
    convert (horizon_in_unit_boundary h2s hV hpos hsmall2).ofReal using 1
    · ext X
      rw [he X]
      simp [f]
  have hfpunit : Tendsto (fun X => deriv f X/((s:ℂ)*Complex.exp ((s:ℂ)*(X:ℂ)))) atBot (𝓝 1) := by
    convert (horizon_in_derivative_unit_boundary h2s hV hpos hsmall2 hVc).ofReal using 1
    · ext X
      rw [hder,he X]
      push_cast
      congr 1
      ring
  have hz : 0 < (s:ℂ).re := by simpa using hs
  have hsq : potentialMass V < ‖(s:ℂ)‖ := by simpa [abs_of_pos hs] using hsmall
  exact (complex_horizon_in_ode_unique hz hV hsq hVc
    (fun X => by rw [(hfd' X).deriv]; exact hfd' X) hfdd hfunit hfpunit).symm

theorem complex_horizon_real_state {s : ℝ} {V : ℝ → ℝ}
    (hs : 0 < s) (hV : Integrable V) (hVc : Continuous V)
    (hpos : ∀ X, 0 ≤ V X) (hsmall : potentialMass V < s) (X : ℝ) :
    deriv (complexHorizonIN V (s:ℂ)) X = ((deriv (horizonIN V (2*s)) X:ℝ):ℂ) := by
  rw [complex_horizon_real_jost hs hV hVc hpos hsmall]
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun X => abs_nonneg _)
  have hd := horizon_in_derivative (by linarith : 0 < 2*s) hV hpos
    (by linarith : potentialMass V < 2*s) hVc X
  rw [←hd.deriv] at hd
  exact hd.ofReal_comp.deriv

theorem physical_complex_horizon_real_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) (hsmall : potentialMass (physicalPotential p ell) < s) (X : ℝ) :
    (complexHorizonIN (physicalPotential p ell) (s:ℂ) X,
      deriv (complexHorizonIN (physicalPotential p ell) (s:ℂ)) X) =
    ((horizonIN (physicalPotential p ell) (2*s) X:ℂ),
      ((deriv (horizonIN (physicalPotential p ell) (2*s)) X:ℝ):ℂ)) := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  exact Prod.ext (congrFun (complex_horizon_real_jost hs hi hc (fun X => (hp X).le) hsmall) X)
    (complex_horizon_real_state hs hi hc (fun X => (hp X).le) hsmall X)

end RWZ
