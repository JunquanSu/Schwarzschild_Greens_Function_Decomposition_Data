import RWZ.ExteriorJostUniform
import RWZ.ExteriorJostIntegral
import RWZ.GreenKernelVolterraPhysical

/-! Exact real-axis interface. This identifies the complex-potential
construction with existing UP values on their actual real potentials.
It does not assert vertical-ray/real-ray contour deformation. -/
namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem real_term (V : ℝ → ℝ) (z : ℂ) (n : ℕ) (x : ℝ) :
    term (fun u => (V u:ℂ)) z n x = complexHorizonTerm V z n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [term,complexHorizonTerm]
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by dsimp only; rw [ih u])

theorem real_envelope (V : ℝ → ℝ) (z : ℂ) (x : ℝ) :
    envelope (fun u => (V u:ℂ)) z x = complexHorizonEnvelope V z x := by
  unfold envelope complexHorizonEnvelope
  exact tsum_congr (fun n => real_term V z n x)

theorem real_wave (V : ℝ → ℝ) (z : ℂ) (x : ℝ) :
    wave (fun u => (V u:ℂ)) z x = complexHorizonIN V z x := by
  simp only [wave,complexHorizonIN,real_envelope]

theorem real_flux (V : ℝ → ℝ) (z : ℂ) (x : ℝ) :
    flux (fun u => (V u:ℂ)) z x = complexHorizonFlux V z x := by
  simp only [flux,complexHorizonFlux,density,complexHorizonDensity,real_envelope]

theorem real_wave_prime (V : ℝ → ℝ) (z : ℂ) (x : ℝ) :
    wavePrime (fun u => (V u:ℂ)) z x = complexHorizonINprime V z x := by
  simp only [wavePrime,complexHorizonINprime,real_envelope,real_flux]

/-- Equality with the existing actual UP, without a mass cutoff. This
is a real-axis equality of independently typed solution constructions,
not the unproved vertical-ray bank identification. -/
theorem up_real_series {V : ℝ → ℝ} {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hV : Integrable V) (hc : Continuous V) (x : ℝ) :
    wave (fun u => (V (-u):ℂ)) s (-x) =
      (GreenKernel.Volt.upClassical hs hs0 hV hc).value x := by
  change wave (fun u => (GreenKernel.reflectedPotential V u:ℂ)) s (-x) = _
  exact real_wave _ _ _

theorem physical_up_real_series (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (x : ℝ) :
    wave (fun u => (physicalPotential p ell (-u):ℂ)) s (-x) =
      (GreenKernel.Volt.upClassical hs hs0
        (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1).value x :=
  up_real_series hs hs0 _ _ x

end RWZ.ExteriorJost
