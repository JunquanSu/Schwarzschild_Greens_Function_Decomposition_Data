import RWZ.ExteriorCollarJost

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

def dampingDomain (eta sig : ℝ) : Set ℂ := {s | 0 < (damping s eta sig).re}

theorem damping_domain_open (eta sig : ℝ) : IsOpen (dampingDomain eta sig) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))

/-- Geometry is FIXED while the frequency varies. Both actual state
rows are holomorphic; the physical potential is independent of s. -/
theorem far_parameter_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} (ha : RayAdmissible h B eta sig) (t : ℝ) :
    AnalyticOnNhd ℂ (fun s => farJost p ell h B eta sig s t) (dampingDomain eta sig) ∧
    AnalyticOnNhd ℂ (fun s => farPrime p ell h B eta sig s t) (dampingDomain eta sig) := by
  have hi := mirror_potential_integrable p ell hell ha
  have hc := mirror_potential_continuous p ell hell ha
  have hz : DifferentiableOn ℂ (fun s => damping s eta sig) (dampingDomain eta sig) := by
    unfold damping
    fun_prop
  have hm : MapsTo (fun s => damping s eta sig) (dampingDomain eta sig) complexHorizonHalfPlane :=
    fun _ hs => hs
  constructor
  · apply DifferentiableOn.analyticOnNhd _ (damping_domain_open eta sig)
    exact (by fun_prop : DifferentiableOn ℂ (fun s => Complex.exp (-s*base h B sig)) _).mul
      ((ExteriorJost.wave_holomorphic hi hc (-t)).comp hz hm)
  · apply DifferentiableOn.analyticOnNhd _ (damping_domain_open eta sig)
    exact (by fun_prop : DifferentiableOn ℂ (fun s => -Complex.exp (-s*base h B sig)/speed eta sig) _).mul
      ((ExteriorJost.wave_prime_holomorphic hi hc (-t)).comp hz hm)

end RWZ.ExteriorCollar
