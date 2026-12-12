import RWZ.DarbouxSpacetimeContactPhysical
namespace RWZ.DarbouxSpacetimeContact
open MeasureTheory
open scoped Topology ContDiff

/-- Actual wrong-minus diagonal is rejected even at the zero frequency factor. -/
theorem physical_wrong_diagonal_rejected (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hdiag : (∫ X, Φ (X,X))≠0) :
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      (∫ P : ℝ×ℝ, upperPhysicalKernel .polar ell hell s hs P.1 P.2*Φ P)≠
      (∫ P : ℝ×ℝ, upperPhysicalKernel .axial ell hell s hs P.1 P.2*
        mixedTest (physicalDarbouxU (multipoleL ell)) Φ P)-(∫ X, Φ (X,X)) := by
  intro he
  have ht := (physical_distribution_contact ell hell s hs hΦ hΦc).2.2.2
  have hz : (2:ℂ)*(∫ X, Φ (X,X))=0 := by linear_combination he-ht
  exact hdiag ((mul_eq_zero.mp hz).resolve_left (by norm_num))

/-- Omitting the delta term is also detectably false on a nonzero diagonal. -/
theorem physical_missing_diagonal_rejected (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hdiag : (∫ X, Φ (X,X))≠0) :
    ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      (∫ P : ℝ×ℝ, upperPhysicalKernel .polar ell hell s hs P.1 P.2*Φ P)≠
      (∫ P : ℝ×ℝ, upperPhysicalKernel .axial ell hell s hs P.1 P.2*
        mixedTest (physicalDarbouxU (multipoleL ell)) Φ P) := by
  intro he
  have ht := (physical_distribution_contact ell hell s hs hΦ hΦc).2.2.2
  apply hdiag
  linear_combination he-ht

/-- Exact local jet algebra controls coefficient positions, not a fitted kernel. -/
noncomputable def mixedJet (sx sy a ax ay axy : ℂ) : ℂ := axy-sy*ax-sx*ay+sx*sy*a

theorem jet_correct : mixedJet 4 5 1 2 3 7=5 := by norm_num [mixedJet]
theorem jet_swapped_coefficients : mixedJet 5 4 1 2 3 7=4 := by norm_num [mixedJet]
theorem jet_missing_mixed : mixedJet 4 5 1 2 3 0= -2 := by norm_num [mixedJet]
theorem chain_both_rows : (2:ℂ)+3=5 := by norm_num
theorem source_W_sign : ((-2:ℂ)-2)/(-4)=1 := by norm_num

end RWZ.DarbouxSpacetimeContact
