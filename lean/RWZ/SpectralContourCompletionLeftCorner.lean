import RWZ.SpectralContourCompletionCornerIntegral
import RWZ.SpectralContourCompletionLeftGeometry

namespace RWZ.SpectralContourCompletion
open Real Set Filter Metric Complex MeasureTheory Finset
open scoped Topology Interval

theorem left_pole_norm (η : ℝ) (hη : η=1 ∨ η= -1) (N : ℕ) :
    ‖leftPole η N‖=(N:ℝ)/2 := by
  rcases hη with rfl|rfl <;>
    simp [leftPole,norm_mul,norm_div,Complex.norm_natCast]

theorem actual_left_lower_corner (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) (σ : ℝ) :
    AnalyticOnNhd ℂ (leftDirectIntegrand p ell hell T X Y) (outerCorner σ (-1) (goodRadius m)) := by
  intro k hk
  have hR : 0<goodRadius m := by unfold goodRadius;positivity
  have hk0 : k≠0 := by intro he;have hh:=hk.2.2.2.2;rw [he,norm_zero] at hh;linarith
  apply actual_left_lower_off_lattice_analytic p ell hell T X Y m hk0
    (by linarith [hk.2.2.2.1]) (by linarith [hk.2.2.1])
  intro he
  obtain ⟨N,hN,heq⟩ := Finset.mem_image.mp he
  have hNm : (N:ℝ)≤(m:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hN).2
  have hn := hk.2.2.2.2
  rw [←heq,left_pole_norm (-1) (Or.inr rfl)] at hn
  unfold goodRadius at hn
  linarith

theorem actual_left_upper_corner (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) (σ : ℝ) :
    AnalyticOnNhd ℂ (leftReflectedGerm p ell hell T X Y) (outerCorner σ 1 (goodRadius m)) := by
  intro k hk
  have hR : 0<goodRadius m := by unfold goodRadius;positivity
  have hk0 : k≠0 := by intro he;have hh:=hk.2.2.2.2;rw [he,norm_zero] at hh;linarith
  apply actual_left_upper_off_lattice_analytic p ell hell T X Y m hk0
    (by linarith [hk.2.2.1]) (by linarith [hk.2.2.2.1])
  intro he
  obtain ⟨N,hN,heq⟩ := Finset.mem_image.mp he
  have hNm : (N:ℝ)≤(m:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hN).2
  have hn := hk.2.2.2.2
  rw [←heq,left_pole_norm 1 (Or.inl rfl)] at hn
  unfold goodRadius at hn
  linarith

/-- Actual quarter-arc/edge identities, BOTH banks and ALL m. All
physical analyticity and absence of corner poles are proved internally. -/
theorem actual_left_quarter_paths (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    cornerArcIntegral (leftDirectIntegrand p ell hell T X Y) σ (-1) (goodRadius m)=
      cornerPathIntegral (leftDirectIntegrand p ell hell T X Y) σ (-1) (goodRadius m) ∧
    cornerArcIntegral (leftReflectedGerm p ell hell T X Y) σ 1 (goodRadius m)=
      cornerPathIntegral (leftReflectedGerm p ell hell T X Y) σ 1 (goodRadius m) := by
  have hR : 0≤goodRadius m := by unfold goodRadius;positivity
  exact ⟨(corner_arc_path_equality hσ (Or.inr rfl) hR
    (actual_left_lower_corner p ell hell T X Y m σ)).2.2.2,
    (corner_arc_path_equality hσ (Or.inl rfl) hR
    (actual_left_upper_corner p ell hell T X Y m σ)).2.2.2⟩

end RWZ.SpectralContourCompletion
