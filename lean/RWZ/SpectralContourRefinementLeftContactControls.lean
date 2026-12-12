import RWZ.SpectralContourRefinementLeftContactSign

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory ASFrequencyIndentation
open scoped Topology

theorem known_lower_tangent_at_zero : kTangent false 1 0= -I := by
  simp [kTangent,tangent,radial,HorizonOriginDirect.side]

theorem known_raw_contact_algebra (P : ℂ) :
    ((Real.pi:ℂ)/2*P+(Real.pi:ℂ)/2*P)/(2*(Real.pi:ℂ))=P/2 := by
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem actual_raw_mixed_not_zero_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) : ¬Tendsto (rawMixedIndentation p ell hell T X Y) (𝓝[>] 0) (𝓝 0) := by
  intro hz
  exact actual_raw_mixed_contact_nonzero p ell hell X Y
    (tendsto_nhds_unique (actual_raw_mixed_contact p ell hell T X Y) hz)

theorem known_source_symmetric (p : Parity) (ell : ℕ) (X Y : ℝ) :
    HorizonOriginDirect.sourceProduct p ell X Y=HorizonOriginDirect.sourceProduct p ell Y X := by
  unfold HorizonOriginDirect.sourceProduct
  ring

end RWZ.SpectralContourRefinement.LeftContact
