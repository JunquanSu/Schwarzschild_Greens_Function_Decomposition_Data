import RWZ.SpectralContourRefinementLeftContactDensity

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory ASFrequencyIndentation
open scoped Topology

noncomputable def fullQuarterArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper left : Bool) (T X Y r : ℝ) : ℂ :=
  ∫ θ in hi left..lo left, fullDensity p ell hell upper left T X Y r θ
noncomputable def directQuarterArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper left : Bool) (T X Y r : ℝ) : ℂ :=
  ∫ θ in hi left..lo left, directDensity p ell hell upper T X Y r θ
noncomputable def reflectedQuarterArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper left : Bool) (T X Y r : ℝ) : ℂ :=
  ∫ θ in hi left..lo left, reflectedDensity p ell hell upper left T X Y r θ

noncomputable def fullArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y r : ℝ) : ℂ :=
  fullQuarterArc p ell hell upper true T X Y r+fullQuarterArc p ell hell upper false T X Y r
noncomputable def reflectedArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y r : ℝ) : ℂ :=
  reflectedQuarterArc p ell hell upper true T X Y r+reflectedQuarterArc p ell hell upper false T X Y r

/-- Literal lower angle dictionary. The same path is phi=-pi UP to0,
not a silently reversed contour. This statement retains dk. -/
theorem lower_angle_point (r θ : ℝ) :
    kPoint false r θ=ASFrequencyIndentation.point 0 (-1) r (-θ) := by
  dsimp [kPoint,HorizonOriginDirect.side,ASFrequencyIndentation.point,radial]
  simp only [Complex.ofReal_neg,Complex.ofReal_one]
  congr 1
  congr 1
  ring

theorem lower_angle_tangent (r θ : ℝ) :
    kTangent false r θ= -tangent (-1) r (-θ) := by
  have hp := lower_angle_point r θ
  simp only [kPoint,ASFrequencyIndentation.point,zero_add] at hp
  have hp' : radial 1 r θ=radial (-1) r (-θ) := by
    simpa only [HorizonOriginDirect.side,Bool.false_eq_true,↓reduceIte] using hp
  simp only [kTangent,HorizonOriginDirect.side,Bool.false_eq_true,↓reduceIte,tangent,
    Complex.ofReal_neg,Complex.ofReal_one]
  rw [hp']
  ring

theorem lower_angle_integral (f : ℂ→ℂ) (r a b : ℝ) :
    (∫ θ in a..b,f (kPoint false r θ)*kTangent false r θ)=
      ∫ φ in -a..-b,f (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ := by
  simp_rw [lower_angle_point,lower_angle_tangent,mul_neg]
  rw [intervalIntegral.integral_neg]
  have hn := intervalIntegral.integral_comp_neg
    (f:=fun φ=>f (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) (a:=a) (b:=b)
  rw [hn]
  exact (intervalIntegral.integral_symm
    (f:=fun φ=>f (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) (-b) (-a)).symm

/-- Actual ordinary lower reflected half-circle, explicitly written in
its two physical banks with phi from -pi UP to0. -/
theorem actual_lower_reflected_angle_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) :
    reflectedArc p ell hell false T X Y r=
      (∫ φ in -Real.pi..-(Real.pi/2),
        weightedReflectedK p ell hell (-1) T X Y (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ)+
      (∫ φ in -(Real.pi/2)..0,
        weightedReflectedK p ell hell 1 T X Y (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ) := by
  unfold reflectedArc reflectedQuarterArc reflectedDensity
  simp only [bank,lo,hi,Bool.false_eq_true,↓reduceIte]
  rw [lower_angle_integral,lower_angle_integral]
  simp only [neg_zero]

/-- The upper reflected half-circle is literally theta pi DOWN to0,
with left bank first, then right bank. -/
theorem actual_upper_reflected_angle_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) :
    reflectedArc p ell hell true T X Y r=
      (∫ θ in Real.pi..(Real.pi/2),
        weightedReflectedK p ell hell (-1) T X Y (ASFrequencyIndentation.point 0 (-1) r θ)*tangent (-1) r θ)+
      (∫ θ in (Real.pi/2)..0,
        weightedReflectedK p ell hell 1 T X Y (ASFrequencyIndentation.point 0 (-1) r θ)*tangent (-1) r θ) := by
  rfl

theorem actual_lower_direct_angle_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) :
    HorizonOriginDirect.originArcLeft p ell hell false T X Y r=
      ∫ φ in -Real.pi..0,HorizonOriginDirect.weightedDirectK p ell hell T X Y
        (ASFrequencyIndentation.point 0 (-1) r φ)*tangent (-1) r φ := by
  simpa only [HorizonOriginDirect.originArcLeft,ASFrequencyIndentation.density,kPoint,kTangent,neg_zero] using
    lower_angle_integral (HorizonOriginDirect.weightedDirectK p ell hell T X Y) r Real.pi 0

end RWZ.SpectralContourRefinement.LeftContact
