import RWZ.SpectralContourCompletionUpperPrimitive

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem actual_upper_horizontal_FTC (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ)
    (y a b : ℝ) (hy : 0≤y) (hn : ∀ t∈uIcc a b,point 1 t y≠0) :
    IntervalIntegrable (fun t => upperIntegrand p ell hell T X Y (point 1 t y)) volume a b ∧
      (∫ t in a..b,upperIntegrand p ell hell T X Y (point 1 t y))=
        upperPrimitive p ell hell T X Y (point 1 b y)-upperPrimitive p ell hell T X Y (point 1 a y) := by
  have hγ : Continuous (fun t : ℝ => point 1 t y) := by unfold point;fun_prop
  have h := actual_upper_curve_FTC p ell hell T X Y (fun t => point 1 t y) (fun _ => (1:ℂ)) hγ continuous_const
    (fun t => by simpa only [Complex.ofReal_one] using point_horizontal_derivative 1 y t) a b
    (fun t ht => ⟨by simpa only [(point_components 1 t y).2] using hy,hn t ht⟩)
  simpa only [one_smul] using h

theorem actual_upper_vertical_FTC (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ)
    (x a b : ℝ) (hx : x≠0) (ha : 0≤a) (hb : 0≤b) :
    IntervalIntegrable (fun t => I*upperIntegrand p ell hell T X Y (point 1 x t)) volume a b ∧
      (∫ t in a..b,I*upperIntegrand p ell hell T X Y (point 1 x t))=
        upperPrimitive p ell hell T X Y (point 1 x b)-upperPrimitive p ell hell T X Y (point 1 x a) := by
  have hγ : Continuous (fun t : ℝ => point 1 x t) := by unfold point;fun_prop
  have hU : ∀ t∈uIcc a b,0≤(point 1 x t).im ∧ point 1 x t≠0 := by
    intro t ht
    refine ⟨?_,?_⟩
    · rw [(point_components 1 x t).2]
      rcases le_total a b with hab|hba
      · rw [uIcc_of_le hab] at ht;exact ha.trans ht.1
      · rw [uIcc_of_ge hba] at ht;exact hb.trans ht.1
    · intro he
      have hre := congrArg Complex.re he
      simp only [(point_components 1 x t).1,one_mul,Complex.zero_re] at hre
      exact hx hre
  have h := actual_upper_curve_FTC p ell hell T X Y (fun t => point 1 x t) (fun _ => I) hγ continuous_const
    (fun t => point_vertical_derivative 1 x t) a b hU
  simpa only [smul_eq_mul] using h

/-- Literal LEFT-to-RIGHT upper origin arc, theta pi DOWN TO zero.
The integral is genuine and includes the exact circle tangent. -/
theorem actual_upper_origin_arc_FTC (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    IntervalIntegrable (fun θ => deriv (circleMap 0 ε) θ •
      upperIntegrand p ell hell T X Y (circleMap 0 ε θ)) volume Real.pi 0 ∧
      (∫ θ in Real.pi..(0:ℝ),deriv (circleMap 0 ε) θ • upperIntegrand p ell hell T X Y (circleMap 0 ε θ))=
        upperPrimitive p ell hell T X Y (ε:ℂ)-upperPrimitive p ell hell T X Y (-(ε:ℂ)) := by
  have hd : Continuous (fun θ : ℝ => deriv (circleMap 0 ε) θ) := by
    simp_rw [deriv_circleMap]
    exact (continuous_circleMap 0 ε).mul continuous_const
  have hU : ∀ θ∈uIcc Real.pi 0,0≤(circleMap 0 ε θ).im ∧ circleMap 0 ε θ≠0 := by
    intro θ hθ
    rw [uIcc_of_ge Real.pi_pos.le] at hθ
    refine ⟨?_,circleMap_ne_center hε.ne'⟩
    have hs := Real.sin_nonneg_of_mem_Icc hθ
    simpa [circleMap,Complex.mul_im,Complex.exp_im] using mul_nonneg hε.le hs
  have h := actual_upper_curve_FTC p ell hell T X Y (circleMap 0 ε) (fun θ => deriv (circleMap 0 ε) θ)
    (continuous_circleMap 0 ε) hd (fun θ => (differentiable_circleMap 0 ε θ).hasDerivAt) Real.pi 0 hU
  have hz : circleMap 0 ε 0=(ε:ℂ) := by simp [circleMap]
  have hp : circleMap 0 ε Real.pi= -(ε:ℂ) := by simp [circleMap,Complex.exp_pi_mul_I]
  simpa only [hz,hp] using h

end RWZ.SpectralContourCompletion
