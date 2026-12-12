import RWZ.LeftOriginShapeReflected

namespace RWZ.LeftOriginShape
open Set Filter Complex HorizonOriginDirect
open scoped Topology Interval

noncomputable def rawMixedRect (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y ε : ℝ) : ℂ :=
  (reflectedUpperRect p ell hell T X Y ε+directRect p ell hell T X Y (-1) ε)/(2*(Real.pi:ℂ))

/-- The raw origin contribution has the positive sign. The external
minus introduced by the finite mixed Cauchy identity is not assumed here. -/
theorem actual_raw_mixed_rectangle_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (rawMixedRect p ell hell T X Y) (𝓝[>] (0:ℝ)) (𝓝 (sourceProduct p ell X Y/2)) := by
  have h := ((actual_reflected_rectangle_limit p ell hell T X Y).add
    (actual_direct_rectangle_limit p ell hell T X Y (-1) (Or.inr rfl))).div_const (2*(Real.pi:ℂ))
  have hc : ((Real.pi:ℂ)/2*sourceProduct p ell X Y+
      -(-1:ℂ)*(Real.pi:ℂ)/2*sourceProduct p ell X Y)/(2*(Real.pi:ℂ))=sourceProduct p ell X Y/2 := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  simp only [Complex.ofReal_neg,Complex.ofReal_one] at h
  rw [hc] at h
  exact h

/-- One common epsilon compares the literal rectangular mixed indentation
with the actual coefficient-defined UHP/LHP half-circle indentation. -/
theorem actual_raw_mixed_rectangle_circle (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun ε : ℝ=>rawMixedRect p ell hell T X Y ε-
      SpectralContourRefinement.LeftContact.rawMixedIndentation p ell hell T X Y ε)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [sub_self] using (actual_raw_mixed_rectangle_limit p ell hell T X Y).sub
    (SpectralContourRefinement.LeftContact.actual_raw_mixed_contact p ell hell T X Y)

/-- Physical-only facade: actual fixed parity/ell and finite coordinates.
No Wronskian, matching, integrability, origin window or desired limit premise. -/
theorem actual_left_origin_shape_bridge (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (_hX : X<0) (_hY : Y<0) :
    (∃ρ : ℝ,0<ρ ∧ ∀ε : ℝ,0<ε → 2*ε≤ρ →
      RectIntegrable (weightedDirectK p ell hell T X Y) 1 ε ∧
      RectIntegrable (reflectedUpperTrace p ell hell T X Y) 1 ε ∧
      reflectedUpperRect p ell hell T X Y ε=fullUpperRect p ell hell T X Y ε-directRect p ell hell T X Y 1 ε) ∧
    (∀η : ℝ,η=1 ∨ η= -1 → Tendsto (directRect p ell hell T X Y η) (𝓝[>] (0:ℝ))
      (𝓝 (-(η:ℂ)*(Real.pi:ℂ)/2*sourceProduct p ell X Y))) ∧
    Tendsto (rawMixedRect p ell hell T X Y) (𝓝[>] (0:ℝ)) (𝓝 (sourceProduct p ell X Y/2)) ∧
    Tendsto (fun ε : ℝ=>rawMixedRect p ell hell T X Y ε-
      SpectralContourRefinement.LeftContact.rawMixedIndentation p ell hell T X Y ε)
      (𝓝[>] (0:ℝ)) (𝓝 0) ∧ sourceProduct p ell X Y/2≠0 :=
  ⟨actual_reflected_rectangle_window p ell hell T X Y,
    fun η hη=>actual_direct_rectangle_limit p ell hell T X Y η hη,
    actual_raw_mixed_rectangle_limit p ell hell T X Y,
    actual_raw_mixed_rectangle_circle p ell hell T X Y,
    div_ne_zero (actual_source_product_nonzero p ell hell X Y) (by norm_num)⟩

end RWZ.LeftOriginShape
