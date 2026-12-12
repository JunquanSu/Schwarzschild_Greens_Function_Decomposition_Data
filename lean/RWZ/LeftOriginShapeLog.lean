import RWZ.SpectralContourCompletionPoleBoxFTC
import RWZ.HorizonOriginDirect

namespace RWZ.LeftOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

noncomputable def rotation (η : ℝ) : ℂ := -(η:ℂ)*I
noncomputable def halfLog (η : ℝ) (z : ℂ) : ℂ := Complex.log (rotation η*z)

theorem rotation_ne_zero {η : ℝ} (hη : η=1 ∨ η= -1) : rotation η≠0 := by
  rcases hη with rfl|rfl <;> simp [rotation]

theorem rotated_slitPlane {η : ℝ} (hη : η=1 ∨ η= -1)
    {z : ℂ} (hz : z≠0) (hi : 0≤η*z.im) : rotation η*z∈slitPlane := by
  have hn : rotation η*z≠0 := mul_ne_zero (rotation_ne_zero hη) hz
  have hr : 0≤(rotation η*z).re := by
    simpa [rotation,Complex.mul_re,Complex.mul_im] using hi
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hpos : 0<(rotation η*z).re
  · exact Or.inl hpos
  · right
    intro him
    exact hn (Complex.ext (le_antisymm (le_of_not_gt hpos) hr) him)

/-- Rotating the logarithm cut avoids both real endpoints of a half
contour. No principal-log continuation across its negative real cut. -/
theorem halfLog_hasDerivAt {η : ℝ} (hη : η=1 ∨ η= -1)
    {z : ℂ} (hz : z≠0) (hi : 0≤η*z.im) :
    HasDerivAt (halfLog η) z⁻¹ z := by
  have h := (Complex.hasDerivAt_log (rotated_slitPlane hη hz hi)).comp z
    ((hasDerivAt_id z).const_mul (rotation η))
  have hd : (rotation η*z)⁻¹*rotation η=z⁻¹ := by
    field_simp [rotation_ne_zero hη,hz]
  simp only [mul_one] at h
  rw [hd] at h
  exact h

theorem halfLog_endpoint_difference {η ε : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε) :
    halfLog η (ε:ℂ)-halfLog η (-(ε:ℂ))= -(η:ℂ)*I*(Real.pi:ℂ) := by
  rcases hη with rfl|rfl
  · have him : (-I*(ε:ℂ)).im<0 := by simp [Complex.mul_im];linarith
    have h := log_neg_lower him
    have he : rotation 1* -(ε:ℂ)= -(-I*(ε:ℂ)) := by simp [rotation]
    unfold halfLog
    rw [he,h]
    simp only [rotation,Complex.ofReal_one,neg_one_mul]
    ring
  · have him : 0<(I*(ε:ℂ)).im := by simpa using hε
    have h := log_neg_upper him
    have he : rotation (-1)* -(ε:ℂ)= -(I*(ε:ℂ)) := by simp [rotation]
    unfold halfLog
    rw [he,h]
    simp only [rotation,Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_mul]
    ring

/-- Genuine curve integral of1/k on the appropriate nonzero closed half
plane, with arbitrary real endpoint order and explicit tangent. -/
theorem halfLog_curve_integral {η : ℝ} (hη : η=1 ∨ η= -1)
    (γ γ' : ℝ→ℂ) (hc : Continuous γ) (hc' : Continuous γ')
    (hd : ∀t : ℝ,HasDerivAt γ (γ' t) t) (a b : ℝ)
    (hdom : ∀t∈uIcc a b,γ t≠0 ∧ 0≤η*(γ t).im) :
    IntervalIntegrable (fun t=>γ' t/γ t) volume a b ∧
      (∫t in a..b,γ' t/γ t)=halfLog η (γ b)-halfLog η (γ a) := by
  have hC : ContinuousOn (fun t=>γ' t/γ t) (uIcc a b) :=
    hc'.continuousOn.div hc.continuousOn (fun t ht=>(hdom t ht).1)
  refine ⟨hC.intervalIntegrable,?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hC.intervalIntegrable
  intro t ht
  have h := (halfLog_hasDerivAt hη (hdom t ht).1 (hdom t ht).2).scomp t (hd t)
  simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using h

end RWZ.LeftOriginShape
