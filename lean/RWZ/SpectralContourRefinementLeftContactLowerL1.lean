import RWZ.SpectralContourRefinementLeftContactFinite

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory ASFrequencyIndentation
open scoped Topology

private theorem lower_angle_l1 (f : ℂ→ℂ) (r a b : ℝ)
    (h : IntervalIntegrable (fun θ=>f (kPoint false r θ)*kTangent false r θ) volume a b) :
    IntervalIntegrable (fun φ=>f (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) volume (-a) (-b) := by
  have hh := (IntervalIntegrable.iff_comp_neg.mp h).neg
  have heq : (fun φ : ℝ=> -(f (kPoint false r (-φ))*kTangent false r (-φ)))=
      (fun φ : ℝ=>f (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) := by
    funext φ
    rw [lower_angle_point,lower_angle_tangent]
    simp only [neg_neg,mul_neg]
  change IntervalIntegrable (fun φ : ℝ=> -(f (kPoint false r (-φ))*kTangent false r (-φ))) volume (-a) (-b) at hh
  rw [heq] at hh
  exact hh

/-- Actual lower cL integrals are genuine Bochner integrals in the literal
phi=-pi UPto0 convention, on EACH physical bank. -/
theorem actual_lower_angle_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ∀ r : ℝ,0<r → r≤ε →
      (∀ left : Bool,
        IntervalIntegrable (fun φ=>ActualFiniteSpectralContour.integrand p ell hell (bank left) T X Y
          (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) volume (-hi left) (-lo left) ∧
        IntervalIntegrable (fun φ=>weightedReflectedK p ell hell (bank left) T X Y
          (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) volume (-hi left) (-lo left)) ∧
      IntervalIntegrable (fun φ=>HorizonOriginDirect.weightedDirectK p ell hell T X Y
        (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) volume (-Real.pi) 0 := by
  obtain ⟨ε₁,_,h₁,_,g₁⟩ := actual_finite_half_split p ell hell T X Y
  obtain ⟨ε₂,h₂,g₂⟩ := actual_direct_density_continuous p ell hell T X Y
  refine ⟨min ε₁ ε₂,lt_min h₁ h₂,?_⟩
  intro r hr hre
  have hi := (g₁ r hr (hre.trans (min_le_left _ _))).1
  refine ⟨?_,?_⟩
  · intro left
    exact ⟨lower_angle_l1 _ r _ _ (hi false left).1,
      lower_angle_l1 _ r _ _ (hi false left).2.2⟩
  · have hD : IntervalIntegrable (directDensity p ell hell false T X Y r) volume Real.pi 0 :=
      (g₂ false r hr (hre.trans (min_le_right _ _))).intervalIntegrable _ _
    simpa only [neg_zero] using lower_angle_l1 (HorizonOriginDirect.weightedDirectK p ell hell T X Y) r Real.pi 0 hD

end RWZ.SpectralContourRefinement.LeftContact
