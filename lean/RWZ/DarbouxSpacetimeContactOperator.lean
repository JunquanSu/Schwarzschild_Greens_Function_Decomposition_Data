import RWZ.DarbouxSpacetimeContactRegularity
import RWZ.DarbouxCompactSourceBank

/-! Apply the proved actual compact-source operator to EVERY Phi(z,·).
No product-test or density restriction and no new inverse premise. -/
namespace RWZ.DarbouxSpacetimeContact
open Set MeasureTheory PhysicalCompactInverse ExteriorJost
open scoped Topology ContDiff

/-- All physical UHP frequencies, including the positive zero factor. -/
theorem physical_on_slice (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (z : ℝ) :
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      physicalAction .polar ell hell s hs (fun y => Φ (z,y)) z=
    deriv (physicalAction .axial ell hell s hs
      (fun y => sourceTest (physicalDarbouxU (multipoleL ell)) Φ (z,y))) z+
      physicalDarbouxU (multipoleL ell) z*
        physicalAction .axial ell hell s hs
          (fun y => sourceTest (physicalDarbouxU (multipoleL ell)) Φ (z,y)) z+Φ (z,z) := by
  have he := congrFun (DarbouxCompactAllUpper.physical_crossmultiplied_identity ell hell s hs
    (slice_C2 hΦ z) (slice_compact hΦc z)) z
  rw [adjoint_slice (physicalDarbouxU (multipoleL ell)) hΦ z] at he
  exact he

/-- Ordinary actual strict banks; W is the natural actual full-W guard.
The frequency guard is derived from the strict damping domain. -/
theorem bank_on_slice (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s∈rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s≠0)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (z : ℝ) :
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      continuedAction .polar ell hell σ s (fun y => Φ (z,y)) z=
    deriv (continuedAction .axial ell hell σ s
      (fun y => sourceTest (physicalDarbouxU (multipoleL ell)) Φ (z,y))) z+
      physicalDarbouxU (multipoleL ell) z*
        continuedAction .axial ell hell σ s
          (fun y => sourceTest (physicalDarbouxU (multipoleL ell)) Φ (z,y)) z+Φ (z,z) := by
  have he := congrFun (DarbouxCompactSource.bank_operator_identity ell hell hσ hd hW
    (slice_C2 hΦ z) (slice_compact hΦc z)) z
  rw [adjoint_slice (physicalDarbouxU (multipoleL ell)) hΦ z] at he
  have hc := ActualBankDarboux.frequency_factor_nonzero ell hd
  rw [he]
  dsimp [darbouxWave]
  field_simp

end RWZ.DarbouxSpacetimeContact
