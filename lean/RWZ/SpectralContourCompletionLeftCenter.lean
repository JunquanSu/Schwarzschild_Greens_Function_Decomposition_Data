import RWZ.SpectralContourCompletionLeftRectangle

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

private theorem left_center_evaluate (s : Finset ℕ) (a : ℕ→ℂ) (rN : ℕ→ℂ)
    (f g : ℂ→ℂ) {l r b t : ℝ} (hlr : l≤r) (hbt : b≤t)
    (hin : ∀N∈s,l<(a N).re ∧ (a N).re<r ∧ b<(a N).im ∧ (a N).im<t)
    (hg : AnalyticOnNhd ℂ g (uIcc l r ×ℂ uIcc b t))
    (he : ∀z : ℂ,z∉s.image a → f z=g z+∑N∈s,rN N/(z-a N)) :
    RectangleIntegrable f l r b t ∧ rectangleBoundary f l r b t=(2*Real.pi:ℂ)*I*∑N∈s,rN N := by
  have hG := rectangle_analytic_integrable g hlr hbt hg
  have hP := left_rectangle_simple_sum s a rN hin
  have hc := left_rectangle_congr_off_centers s a hin he
  refine ⟨hc.1.mpr (rectangle_integrable_add hG hP.1),?_⟩
  rw [hc.2,rectangle_boundary_add hG hP.1,rectangle_boundary_analytic_zero g l r b t hg,hP.2,zero_add]

/-- ALL lower horizon lattice poles, with their true physical residues,
are evaluated on ONE finite center rectangle. No simple-pole premise,
local source-dependent radius, missing low-N term or AS deletion occurs. -/
theorem actual_left_lower_center (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) {ε : ℝ} (hε : 0<ε) (hεq : ε<1/4)
    (hεR : ε<goodRadius m) :
    RectangleIntegrable (leftDirectIntegrand p ell hell T X Y) (-ε) ε (-goodRadius m) (-ε) ∧
      rectangleBoundary (leftDirectIntegrand p ell hell T X Y) (-ε) ε (-goodRadius m) (-ε)=
        (2*Real.pi:ℂ)*I*∑N∈Finset.Icc 1 m,
          (Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y := by
  obtain ⟨g,hg,hge⟩ := actual_left_lower_finite_simple_removal p ell hell T X Y m
  apply left_center_evaluate (Finset.Icc 1 m) (leftPole (-1))
    (fun N=>(Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)
    (leftDirectIntegrand p ell hell T X Y) g (by linarith) (neg_le_neg hεR.le)
  · intro N hN
    have hn := Finset.mem_Icc.mp hN
    have hmin : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hn.1
    have hmax : (N:ℝ)≤(m:ℝ) := by exact_mod_cast hn.2
    rw [(left_pole_coordinates (-1) N).1,(left_pole_coordinates (-1) N).2]
    unfold goodRadius
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro k hk
    rw [uIcc_of_le (by linarith : -ε≤ε),uIcc_of_le (neg_le_neg hεR.le)] at hk
    apply hg
    refine ⟨hk.2.1,by linarith [hk.2.2],?_⟩
    intro heq
    have hh := hk.2.2
    rw [heq,Complex.zero_im] at hh
    linarith
  · intro k hk
    have he := hge k hk
    linear_combination -he

theorem actual_left_upper_center (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) {ε : ℝ} (hε : 0<ε) (hεq : ε<1/4)
    (hεR : ε<goodRadius m) :
    RectangleIntegrable (leftReflectedGerm p ell hell T X Y) (-ε) ε ε (goodRadius m) ∧
      rectangleBoundary (leftReflectedGerm p ell hell T X Y) (-ε) ε ε (goodRadius m)=
        (2*Real.pi:ℂ)*I*∑N∈Finset.Icc 1 m,
          -((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y) := by
  obtain ⟨g,hg,hge⟩ := actual_left_upper_finite_simple_removal p ell hell T X Y m
  apply left_center_evaluate (Finset.Icc 1 m) (leftPole 1)
    (fun N=> -((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y))
    (leftReflectedGerm p ell hell T X Y) g (by linarith) hεR.le
  · intro N hN
    have hn := Finset.mem_Icc.mp hN
    have hmin : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hn.1
    have hmax : (N:ℝ)≤(m:ℝ) := by exact_mod_cast hn.2
    rw [(left_pole_coordinates 1 N).1,(left_pole_coordinates 1 N).2]
    unfold goodRadius
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro k hk
    rw [uIcc_of_le (by linarith : -ε≤ε),uIcc_of_le hεR.le] at hk
    apply hg
    refine ⟨by linarith [hk.2.1],hk.2.2,?_⟩
    intro heq
    have hh := hk.2.1
    rw [heq,Complex.zero_im] at hh
    linarith
  · intro k hk
    have he := hge k hk
    linear_combination -he

end RWZ.SpectralContourCompletion
