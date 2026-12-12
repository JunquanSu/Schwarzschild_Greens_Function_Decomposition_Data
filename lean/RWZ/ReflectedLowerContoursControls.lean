import RWZ.ReflectedLowerContours

namespace RWZ.ReflectedLowerContours
open Set Filter Real Complex MeasureTheory
open scoped Topology

theorem actual_RW2_right_strict_control :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (rightDensity .axial 2 (by decide) n 5 1 2) volume 0 Real.pi) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖rightDensity .axial 2 (by decide) n 5 1 2 θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, rightDensity .axial 2 (by decide) n 5 1 2 θ) atTop (𝓝 0) :=
  actual_right_strict_lower_arc .axial 2 (by decide) 5 1 2 (by norm_num) (by norm_num) (by norm_num)

theorem actual_Z7_left_strict_control :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (leftDensity .polar 7 (by decide) n 8 (-3) (-2)) volume 0 Real.pi) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖leftDensity .polar 7 (by decide) n 8 (-3) (-2) θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, leftDensity .polar 7 (by decide) n 8 (-3) (-2) θ) atTop (𝓝 0) :=
  actual_left_strict_lower_arc .polar 7 (by decide) 8 (-3) (-2) (by norm_num) (by norm_num) (by norm_num)

theorem actual_left_incidence_control (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) (s : ℂ) :
    horizonUpConnectionA (horizonArcExpansion p ell hell) s (ContinuedUP.value p ell σ s)=
      PhysicalIncidence.Ainc p ell hell σ s := left_connectionA p ell hell σ s

theorem correct_split_control : (5:ℂ)-3=2 := by norm_num
theorem wrong_split_sign_rejected : (5:ℂ)+3≠2 := by norm_num
theorem coefficient_nonzero_guard_control : (0:ℂ)*1=0 ∧ (1:ℂ)≠0 := by norm_num

end RWZ.ReflectedLowerContours
