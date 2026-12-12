import RWZ.DarbouxSpacetimeContactBridge
import RWZ.DarbouxSpacetimeContactOperator

/-! Literal actual ALL-test two-variable distribution contact. Both
coordinates are spatial; there is no time-equality assertion. -/
namespace RWZ.DarbouxSpacetimeContact
open Set MeasureTheory GreenKernel PhysicalCompactInverse ExteriorJost
open scoped Topology ContDiff

/-- ALL compact smooth Phi on R², actual UHP including s=+gamma.
No C guard, desired derivative, bound, integrability or contact premise. -/
theorem physical_distribution_contact (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    Integrable (fun P : ℝ×ℝ => upperPhysicalKernel .polar ell hell s hs P.1 P.2*Φ P) ∧
    Integrable (fun P : ℝ×ℝ => upperPhysicalKernel .axial ell hell s hs P.1 P.2*
      mixedTest (physicalDarbouxU (multipoleL ell)) Φ P) ∧
    Integrable (fun X => Φ (X,X)) ∧
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      (∫ P : ℝ×ℝ, upperPhysicalKernel .polar ell hell s hs P.1 P.2*Φ P)=
      (∫ P : ℝ×ℝ, upperPhysicalKernel .axial ell hell s hs P.1 P.2*
        mixedTest (physicalDarbouxU (multipoleL ell)) Φ P)+(∫ X, Φ (X,X)) :=
  full_pairing (physicalIN .axial ell hell s hs) (physicalUP .axial ell hell s hs)
    (physicalIN .polar ell hell s hs) (physicalUP .polar ell hell s hs)
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) (super_C1 (multipole_L_bound ell hell))
    hΦ hΦc (physical_on_slice ell hell s hs hΦ hΦc)

/-- BOTH actual ordinary strict banks; natural nonpole guard is actual RW W.
C!=0 follows from strict damping inside the frozen operator theorem. -/
theorem bank_distribution_contact (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s∈rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s≠0)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    Integrable (fun P : ℝ×ℝ => ContinuedUP.green .polar ell hell σ s P.1 P.2*Φ P) ∧
    Integrable (fun P : ℝ×ℝ => ContinuedUP.green .axial ell hell σ s P.1 P.2*
      mixedTest (physicalDarbouxU (multipoleL ell)) Φ P) ∧
    Integrable (fun X => Φ (X,X)) ∧
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      (∫ P : ℝ×ℝ, ContinuedUP.green .polar ell hell σ s P.1 P.2*Φ P)=
      (∫ P : ℝ×ℝ, ContinuedUP.green .axial ell hell σ s P.1 P.2*
        mixedTest (physicalDarbouxU (multipoleL ell)) Φ P)+(∫ X, Φ (X,X)) :=
  full_pairing (ContinuedUP.incoming .axial ell hell s) (ContinuedUP.classical .axial ell hell σ s)
    (ContinuedUP.incoming .polar ell hell s) (ContinuedUP.classical .polar ell hell σ s)
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) (super_C1 (multipole_L_bound ell hell))
    hΦ hΦc (bank_on_slice ell hell hσ hd hW hΦ hΦc)

/-- The full literal ordinary-partial pairing requested by the manuscript. -/
theorem physical_distribution_contact_derivatives (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : 0<s.re) {Φ : ℝ×ℝ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      (∫ P : ℝ×ℝ, upperPhysicalKernel .polar ell hell s hs P.1 P.2*Φ P)=
      (∫ P : ℝ×ℝ, upperPhysicalKernel .axial ell hell s hs P.1 P.2*
        (deriv (fun x => deriv (fun y => Φ (x,y)) P.2) P.1-
          physicalDarbouxU (multipoleL ell) P.2*deriv (fun x => Φ (x,P.2)) P.1-
          physicalDarbouxU (multipoleL ell) P.1*deriv (fun y => Φ (P.1,y)) P.2+
          physicalDarbouxU (multipoleL ell) P.1*physicalDarbouxU (multipoleL ell) P.2*Φ P))+
        (∫ X, Φ (X,X)) := by
  have he := funext (mixedTest_derivatives (physicalDarbouxU (multipoleL ell)) hΦ)
  have h := (physical_distribution_contact ell hell s hs hΦ hΦc).2.2.2
  rw [he] at h
  exact h

end RWZ.DarbouxSpacetimeContact
