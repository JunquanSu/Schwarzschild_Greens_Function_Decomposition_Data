import RWZ.RegularizedIncidenceQuadrantNIA
import RWZ.RegularizedIncidenceQuadrantCircles
import RWZ.QuadrantMaximumGeometry

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric Complex Real Bornology
open scoped Topology

theorem actual_positive_real_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ‖value p ell hell (R:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := actual_positive_real_axis_rate p ell hell
  refine ⟨C+1,by positivity,?_⟩
  intro R hR
  have hn : 0 < R := by linarith
  have he := (hb R hR).trans ((div_le_iff₀ hn).mpr (le_mul_of_one_le_right hC.le hR))
  calc
    _ = ‖(value p ell hell (R:ℂ)-1)+1‖ := by rw [sub_add_cancel]
    _ ≤ ‖value p ell hell (R:ℂ)-1‖+‖(1:ℂ)‖ := norm_add_le _ _
    _ ≤ C+1 := by rw [norm_one]; linarith

/-- The ACTUAL backend satisfies the differentiable/continuous contract
on every exterior quarter-annulus. Geometry and family facts are proved,
not supplied as hypotheses to a physical boundedness conclusion. -/
theorem actual_diffContOnCl (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {r R : ℝ} (hr : originRadius p ell ≤ r) :
    DiffContOnCl ℂ (value p ell hell) (fourthQuadrantAnnulus r R) := by
  constructor
  · intro k hk
    exact (value_analytic p ell hell hk.1).differentiableAt.differentiableWithinAt
  · apply (value_continuous_closed_exterior p ell hell).mono
    intro k hk
    have hc := fourth_quadrant_annulus_closure_subset r R hk
    exact ⟨hc.1,hc.2.1,hr.trans hc.2.2.1⟩

/-- Uniform boundedness of the actual RW right-bank regularized
incidence on the ENTIRE fourth quadrant outside one fixed disk.
Locke's independent N1 controls the NIA boundary; actual column bounds
control the full good circles. No inverse W, desired F bound or error is
a premise. Polar NIA matching is not asserted by this RW theorem. -/
theorem actual_RW_global_bound (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 M : ℝ, 1 ≤ R0 ∧ 0 < M ∧ ∀ k : ℂ,
      0 ≤ k.re → k.im ≤ 0 → R0 ≤ ‖k‖ → ‖value .axial ell hell k‖ ≤ M := by
  obtain ⟨CC,hCC,J0,hbC⟩ := actual_fourth_good_circle_bound .axial ell hell
  obtain ⟨CR,hCR,hbR⟩ := actual_positive_real_bound .axial ell hell
  obtain ⟨RN,hRN,hbN⟩ := actual_NIA_bound ell hell
  obtain ⟨J1,hJ1⟩ := Filter.eventually_atTop.mp (good_radius_atTop.eventually_ge_atTop
    (max (originRadius .axial ell) RN))
  let J := max J0 J1
  let r := goodRadius J
  have hJJ0 : J0 ≤ J := le_max_left _ _
  have hJJ1 : J1 ≤ J := le_max_right _ _
  have hrO : originRadius .axial ell ≤ r := (le_max_left _ _).trans (hJ1 J hJJ1)
  have hrN : RN ≤ r := (le_max_right _ _).trans (hJ1 J hJJ1)
  have hr1 : 1 ≤ r := hRN.trans hrN
  let M := CC+CR+5
  have hM : 0 < M := by dsimp [M]; positivity
  have haxisR (k : ℂ) (hre : 0 ≤ k.re) (him : k.im=0) (hn : r ≤ ‖k‖) :
      ‖value .axial ell hell k‖ ≤ M := by
    have he : k=(k.re:ℂ) := by apply Complex.ext <;> simp [him]
    have hnorm : ‖k‖=k.re := by
      calc
        _ = ‖(k.re:ℂ)‖ := congrArg norm he
        _ = k.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hre]
    have hR : 1 ≤ k.re := by rw [←hnorm]; exact hr1.trans hn
    rw [he]
    exact (hbR k.re hR).trans (by dsimp [M]; linarith)
  have haxisN (k : ℂ) (hre : k.re=0) (him : k.im ≤ 0) (hn : r ≤ ‖k‖) :
      ‖value .axial ell hell k‖ ≤ M := by
    have he : k= -I*((-k.im:ℝ):ℂ) := by apply Complex.ext <;> simp [hre,Complex.mul_re,Complex.mul_im]
    have hnorm : ‖k‖= -k.im := by
      calc
        _ = ‖-I*((-k.im:ℝ):ℂ)‖ := congrArg norm he
        _ = -k.im := by simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos him]
    have hR : RN ≤ -k.im := by rw [←hnorm]; exact hrN.trans hn
    rw [he]
    exact (hbN (-k.im) hR).trans (by dsimp [M]; linarith)
  refine ⟨r,M,hr1,hM,?_⟩
  intro k hre him hnorm
  by_cases hx : k.re=0
  · exact haxisN k hx him hnorm
  by_cases hy : k.im=0
  · exact haxisR k hre hy hnorm
  by_cases hi : ‖k‖=r
  · exact (hbC J hJJ0 k hi hre him).trans (by dsimp [M]; linarith)
  obtain ⟨j,hj,hjR⟩ := ((eventually_ge_atTop J0).and
    (good_radius_atTop.eventually_gt_atTop ‖k‖)).exists
  have hd := actual_diffContOnCl .axial ell hell (R:=goodRadius j) hrO
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (fourth_quadrant_annulus_bounded r (goodRadius j)) hd
    (C:=M) (fun z hz => ?_) (subset_closure (show k ∈ fourthQuadrantAnnulus r (goodRadius j) from
      ⟨lt_of_le_of_ne hre (Ne.symm hx),lt_of_le_of_ne him hy,
        lt_of_le_of_ne hnorm (Ne.symm hi),hjR⟩))
  obtain ⟨hc,he⟩ := fourth_quadrant_annulus_frontier r (goodRadius j) hz
  rcases he with hx|hy|hi|ho
  · exact haxisN z hx hc.2.1 hc.2.2.1
  · exact haxisR z hc.1 hy hc.2.2.1
  · exact (hbC J hJJ0 z hi hc.1 hc.2.1).trans (by dsimp [M]; linarith)
  · exact (hbC j hj z ho hc.1 hc.2.1).trans (by dsimp [M]; linarith)

end RWZ.RegularizedIncidenceQuadrant
