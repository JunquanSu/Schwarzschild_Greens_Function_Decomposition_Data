import RWZ.SpectralContourCompletionRectangleLower
import RWZ.SpectralContourCompletionUpperEnds

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- The literal three outer Cartesian sides at the SAME explicit R_n,
including both upper finite-height portions. It is Gauss's clockwise
outerBoundary whenever the actual plan has radius R_n. -/
noncomputable def fullRectangleBoundary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (c T X Y : ℝ) : ℂ :=
  -hEdge (integrand p ell hell 1 T X Y) 1 0 (goodRadius n) (-goodRadius n)-
    I*vEdge (integrand p ell hell 1 T X Y) 1 (goodRadius n) (-goodRadius n) c-
    hEdge (integrand p ell hell (-1) T X Y) (-1) 0 (goodRadius n) (-goodRadius n)+
    I*vEdge (integrand p ell hell (-1) T X Y) (-1) (goodRadius n) (-goodRadius n) c

theorem rectangle_upper_bank_integral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {η : ℝ} (hη : η=1 ∨ η= -1) (n : ℕ) (c : ℝ) (hc : 0<c) (T X Y : ℝ) :
    IntervalIntegrable (fun y => integrand p ell hell η T X Y (point η (goodRadius n) y)) volume 0 c ∧
      I*vEdge (integrand p ell hell η T X Y) η (goodRadius n) 0 c=
        upperEnd p ell hell η n c T X Y := by
  have hI := (actual_upper_end_vanishes p ell hell hη c hc T X Y).1 n
  have hd (y : ℝ) := upper_end_bank_dictionary p ell hell hη (good_radius_positive n) T X Y y
  have hI' : IntervalIntegrable (fun y => I*integrand p ell hell η T X Y (point η (goodRadius n) y)) volume 0 c := by
    simpa only [hd] using hI
  have hF := hI'.const_mul (-I)
  have hcoef : (-I)*I=(1:ℂ) := by norm_num
  have hF' : IntervalIntegrable (fun y => integrand p ell hell η T X Y (point η (goodRadius n) y)) volume 0 c := by
    simpa only [←mul_assoc,hcoef,one_mul] using hF
  refine ⟨hF',?_⟩
  unfold vEdge upperEnd
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  exact congrArg (fun z : ℂ => I*z) (hd y).symm

theorem rectangle_boundary_split (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (c : ℝ) (hc : 0<c) (T X Y : ℝ)
    (hlo : ∀ (σ : ℝ),(σ=1 ∨ σ= -1) →
      IntervalIntegrable (fun y => integrand p ell hell σ T X Y
        (point σ (goodRadius n) y)) volume (-goodRadius n) 0) :
    fullRectangleBoundary p ell hell n c T X Y=
      lowerRectangleBoundary p ell hell n T X Y-upperEnd p ell hell 1 n c T X Y+
        upperEnd p ell hell (-1) n c T X Y := by
  have hp := rectangle_upper_bank_integral p ell hell (Or.inl rfl) n c hc T X Y
  have hm := rectangle_upper_bank_integral p ell hell (Or.inr rfl) n c hc T X Y
  have hps := (intervalIntegral.integral_add_adjacent_intervals (hlo 1 (Or.inl rfl)) hp.1).symm
  have hms := (intervalIntegral.integral_add_adjacent_intervals (hlo (-1) (Or.inr rfl)) hm.1).symm
  change vEdge (integrand p ell hell 1 T X Y) 1 (goodRadius n) (-goodRadius n) c=
    vEdge (integrand p ell hell 1 T X Y) 1 (goodRadius n) (-goodRadius n) 0+
      vEdge (integrand p ell hell 1 T X Y) 1 (goodRadius n) 0 c at hps
  change vEdge (integrand p ell hell (-1) T X Y) (-1) (goodRadius n) (-goodRadius n) c=
    vEdge (integrand p ell hell (-1) T X Y) (-1) (goodRadius n) (-goodRadius n) 0+
      vEdge (integrand p ell hell (-1) T X Y) (-1) (goodRadius n) 0 c at hms
  unfold fullRectangleBoundary lowerRectangleBoundary
  rw [hps,hms,←hp.2,←hm.2]
  ring

/-- The actual full outer Cartesian boundary vanishes at strict late
times. The finite UHP ends were separately estimated, not discarded. -/
theorem actual_full_rectangle_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hT : |X|+|Y|<T) :
    Tendsto (fun n : ℕ => fullRectangleBoundary p ell hell n c T X Y) atTop (𝓝 0) := by
  have hlo := actual_lower_rectangle_vanishes p ell hell T X Y hT
  have hp := (actual_upper_end_vanishes p ell hell (Or.inl rfl) c hc T X Y).2
  have hm := (actual_upper_end_vanishes p ell hell (Or.inr rfl) c hc T X Y).2
  have hlim := (hlo.2.sub hp).add hm
  have he : ∀ᶠ n : ℕ in atTop,
      lowerRectangleBoundary p ell hell n T X Y-upperEnd p ell hell 1 n c T X Y+
        upperEnd p ell hell (-1) n c T X Y=fullRectangleBoundary p ell hell n c T X Y := by
    filter_upwards [hlo.1] with n hn
    exact (rectangle_boundary_split p ell hell n c hc T X Y (fun σ hσ => (hn σ hσ).2)).symm
  simpa only [sub_zero,add_zero] using hlim.congr' he

theorem actual_plan_outer_at_good_radius (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {c : ℝ} (P : ContourPlan ell hell c) (n : ℕ) (hR : P.R=goodRadius n) (T X Y : ℝ) :
    outerBoundary ell hell P p T X Y=fullRectangleBoundary p ell hell n c T X Y := by
  simp only [outerBoundary,fullRectangleBoundary,hR]

end RWZ.SpectralContourCompletion
