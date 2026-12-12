import RWZ.PIAActualConvergence

namespace RWZ.RightJost
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem actual_pia_control_front (p : Parity) :
    ∃ a : ℝ, 0<a ∧ (∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in a..B,piaCutDensity p 2 ν 2 3 5) atTop (𝓝 l)) ∧
      ¬ IntegrableOn (fun ν => piaCutDensity p 2 ν 2 3 5) (Ioi a) := by
  convert pia_actual_front_convergence p 2 (by norm_num)
    (by norm_num : 0<(2:ℝ)) (by norm_num : 0<(3:ℝ)) using 1 <;> norm_num

theorem actual_pia_control_exterior (p : Parity) :
    ¬ ∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in (1:ℝ)..B,piaCutDensity p 2 ν 2 3 6) atTop (𝓝 l) :=
  pia_actual_exterior_divergence p 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem actual_pia_control_strict_high_ell (p : Parity) :
    IntegrableOn (fun ν => piaCutDensity p 32 ν 3 2 4) (Ioi 1) :=
  pia_actual_strict_absolute p 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end RWZ.RightJost
