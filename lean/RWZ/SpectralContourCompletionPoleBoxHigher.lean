import RWZ.SpectralContourCompletionPoleBoxInverse

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

noncomputable def higherPolePrimitive (a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  -(((n+1:ℕ):ℂ)⁻¹)*((z-a)⁻¹)^(n+1)

theorem higher_pole_primitive_derivative (a : ℂ) (n : ℕ) {z : ℂ} (hz : z-a≠0) :
    HasDerivAt (higherPolePrimitive a n) (((z-a)⁻¹)^(n+2)) z := by
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd := ((((hasDerivAt_id z).sub_const a).inv hz).pow (n+1)).const_mul (-(((n+1:ℕ):ℂ)⁻¹))
  have he : -(((n+1:ℕ):ℂ)⁻¹)*(((n+1:ℕ):ℂ)*((z-a)⁻¹)^n*((-1:ℂ)/(z-a)^2))=
      ((z-a)⁻¹)^(n+2) := by
    rw [neg_div,one_div,←inv_pow]
    calc
      _=((((n+1:ℕ):ℂ)⁻¹)*((n+1:ℕ):ℂ))*(((z-a)⁻¹)^n*((z-a)⁻¹)^2) := by ring
      _=_ := by rw [inv_mul_cancel₀ hn,one_mul,←pow_add]
  have hd' : HasDerivAt (higherPolePrimitive a n)
      (-(((n+1:ℕ):ℂ)⁻¹)*(((n+1:ℕ):ℂ)*((z-a)⁻¹)^n*((-1:ℂ)/(z-a)^2))) z := by
    simpa only [higherPolePrimitive,id_eq,Nat.add_sub_cancel] using hd
  rw [he] at hd'
  exact hd'

/-- Every higher rational principal part has zero rectangle period.
The proof uses its actual single-valued primitive, with both edge
derivatives retained, not an assumed simple-pole classification. -/
theorem rectangle_higher_power (a : ℂ) (n : ℕ) {l r b t : ℝ}
    (hl : l<a.re) (hr : a.re<r) (hb : b<a.im) (ht : a.im<t) :
    RectangleIntegrable (fun z => ((z-a)⁻¹)^(n+2)) l r b t ∧
      rectangleBoundary (fun z => ((z-a)⁻¹)^(n+2)) l r b t=0 := by
  have hcB := (horizontal_inverse_continuous a hb.ne).pow (n+2)
  have hcT := (horizontal_inverse_continuous a ht.ne').pow (n+2)
  have hcR := (vertical_inverse_continuous a hr.ne').pow (n+2)
  have hcL := (vertical_inverse_continuous a hl.ne).pow (n+2)
  have hB := horizontal_primitive_integral (fun z => ((z-a)⁻¹)^(n+2))
    (higherPolePrimitive a n) l r b hcB.continuousOn
    (fun x _ => higher_pole_primitive_derivative a n (horizontal_difference_ne_zero a hb.ne x))
  have hT := horizontal_primitive_integral (fun z => ((z-a)⁻¹)^(n+2))
    (higherPolePrimitive a n) l r t hcT.continuousOn
    (fun x _ => higher_pole_primitive_derivative a n (horizontal_difference_ne_zero a ht.ne' x))
  have hR := vertical_primitive_integral (fun z => ((z-a)⁻¹)^(n+2))
    (higherPolePrimitive a n) b t r hcR.continuousOn
    (fun y _ => higher_pole_primitive_derivative a n (vertical_difference_ne_zero a hr.ne' y))
  have hL := vertical_primitive_integral (fun z => ((z-a)⁻¹)^(n+2))
    (higherPolePrimitive a n) b t l hcL.continuousOn
    (fun y _ => higher_pole_primitive_derivative a n (vertical_difference_ne_zero a hl.ne y))
  refine ⟨⟨hcB.continuousOn.intervalIntegrable,hcT.continuousOn.intervalIntegrable,hcR.continuousOn.intervalIntegrable,hcL.continuousOn.intervalIntegrable⟩,?_⟩
  unfold rectangleBoundary
  rw [hB,hT,hR,hL]
  ring

end RWZ.SpectralContourCompletion
