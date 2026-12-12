import RWZ.SpectralContourCompletionUpperEndBound
import RWZ.GoodCircles

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

noncomputable def upperEnd (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (η : ℝ) (n : ℕ) (c T X Y : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..c,I*upperIntegrand p ell hell T X Y (point 1 (η*goodRadius n) y)

theorem upper_end_bank_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {η R : ℝ} (hη : η=1 ∨ η= -1) (hR : 0<R) (T X Y y : ℝ) :
    upperIntegrand p ell hell T X Y (point 1 (η*R) y)=
      integrand p ell hell η T X Y (point η R y) := by
  rcases hη with rfl|rfl
  · simp [upperIntegrand,point,hR.le]
  · simp [upperIntegrand,point,not_le_of_gt (neg_neg_of_pos hR)]

/-- Both finite-height UHP ends are genuine Bochner integrals and vanish
on the SAME explicit radius sequence. Every finite real T,X,Y is allowed. -/
theorem actual_upper_end_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {η : ℝ} (hη : η=1 ∨ η= -1) (c : ℝ) (hc : 0<c) (T X Y : ℝ) :
    (∀ n : ℕ,IntervalIntegrable (fun y => I*upperIntegrand p ell hell T X Y
      (point 1 (η*goodRadius n) y)) volume 0 c) ∧
    Tendsto (fun n : ℕ => upperEnd p ell hell η n c T X Y) atTop (𝓝 0) := by
  have hη0 : η≠0 := by rcases hη with rfl|rfl <;> norm_num
  have hL1 (n : ℕ) := (actual_upper_vertical_FTC p ell hell T X Y (η*goodRadius n) 0 c
    (mul_ne_zero hη0 (good_radius_positive n).ne') le_rfl hc.le).1
  let Q := potentialMass (physicalPotential p ell)
  let D := Real.exp (c*|T|)*(1+Q)/2
  have hLim : Tendsto (fun n : ℕ => D/goodRadius n*c) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp good_radius_atTop).const_mul (D*c)
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero,zero_mul,mul_assoc,mul_comm,mul_left_comm] using hh
  refine ⟨hL1,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hLim
  filter_upwards [good_radius_atTop.eventually_ge_atTop (max 1 Q)] with n hn
  have hR : 1≤goodRadius n := (le_max_left _ _).trans hn
  have hQ : Q≤goodRadius n := (le_max_right _ _).trans hn
  have hx : |η*goodRadius n|=goodRadius n := by
    rcases hη with rfl|rfl <;> simp [abs_of_pos (good_radius_positive n)]
  have hb : ‖upperEnd p ell hell η n c T X Y‖≤D/goodRadius n*|c-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hc.le] at hy
    exact upper_end_point_bound p ell hell T X Y c hR hQ hx hy.1 hy.2
  simpa only [sub_zero,abs_of_pos hc] using hb

end RWZ.SpectralContourCompletion
