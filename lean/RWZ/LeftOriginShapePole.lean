import RWZ.LeftOriginShapeGeometry

namespace RWZ.LeftOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- The literal three-edge pole integral; both orientations and all three
ordinary integrability facts are derived, not supplied. -/
theorem rectangle_inverse_integral {η ε : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε) :
    RectIntegrable (fun k : ℂ=>1/k) η ε ∧
      rectArc (fun k : ℂ=>1/k) η ε= -(η:ℂ)*I*(Real.pi:ℂ) := by
  have hL := halfLog_curve_integral hη (fun y=>point 1 (-ε) y) (fun _=>I)
    (by unfold point;fun_prop) continuous_const
    (fun y=>point_vertical_derivative 1 (-ε) y) 0 (η*ε)
    (fun y hy=>vertical_half_domain hη hε (neg_ne_zero.mpr hε.ne') hy)
  have hH := halfLog_curve_integral hη (fun x=>point 1 x (η*ε)) (fun _=>(1:ℂ))
    (by unfold point;fun_prop) continuous_const
    (fun x=>by simpa only [Complex.ofReal_one] using point_horizontal_derivative 1 (η*ε) x) (-ε) ε
    (fun x _=>horizontal_half_domain hη hε)
  have hR := halfLog_curve_integral hη (fun y=>point 1 ε y) (fun _=>I)
    (by unfold point;fun_prop) continuous_const
    (fun y=>point_vertical_derivative 1 ε y) (η*ε) 0
    (fun y hy=>vertical_half_domain hη hε hε.ne' (by rwa [uIcc_comm] at hy))
  have hl : IntervalIntegrable (fun y=>I*(1/point 1 (-ε) y)) volume 0 (η*ε) := by
    simpa only [div_eq_mul_inv,one_mul] using hL.1
  have hh : IntervalIntegrable (fun x=>(1:ℂ)/point 1 x (η*ε)) volume (-ε) ε := hH.1
  have hr : IntervalIntegrable (fun y=>I*(1/point 1 ε y)) volume (η*ε) 0 := by
    simpa only [div_eq_mul_inv,one_mul] using hR.1
  refine ⟨⟨hl,hh,hr⟩,?_⟩
  have heL : (∫y in (0:ℝ)..η*ε,I*(1/point 1 (-ε) y))=
      halfLog η (point 1 (-ε) (η*ε))-halfLog η (point 1 (-ε) 0) := by
    simpa only [div_eq_mul_inv,one_mul] using hL.2
  have heR : (∫y in η*ε..(0:ℝ),I*(1/point 1 ε y))=
      halfLog η (point 1 ε 0)-halfLog η (point 1 ε (η*ε)) := by
    simpa only [div_eq_mul_inv,one_mul] using hR.2
  calc
    _=halfLog η (point 1 ε 0)-halfLog η (point 1 (-ε) 0) := by
      unfold rectArc
      rw [heL,hH.2,heR]
      ring
    _=_ := by simpa only [point,one_mul,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_neg] using
      halfLog_endpoint_difference hη hε

end RWZ.LeftOriginShape
