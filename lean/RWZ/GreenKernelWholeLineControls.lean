import RWZ.GreenKernelWholeLine

namespace RWZ.GreenKernel.WholeLineControls
open Set Filter MeasureTheory
open scoped Topology

/-- Nonzero integrable input: the cutoff limit recovers the independently
known unit-interval integral. This tests exhaustion, not the continuous-
potential physical theorem. -/
theorem unit_interval_exhaustion :
    Tendsto (fun R : ℝ => ∫ t in -R..R,
      (Icc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) t) atTop (𝓝 (1:ℂ)) := by
  have hg : Integrable ((Icc (0:ℝ) 1).indicator (fun _ => (1:ℂ))) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const.2 (Or.inr (by simp)))
  have hi : (∫ t : ℝ, (Icc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) t) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    norm_num [Measure.real]
  simpa only [hi] using symmetric_integral_tendsto hg

theorem unit_interval_wrong_zero_limit :
    ¬ Tendsto (fun R : ℝ => ∫ t in -R..R,
      (Icc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) t) atTop (𝓝 (0:ℂ)) := by
  intro h
  have he := tendsto_nhds_unique unit_interval_exhaustion h
  exact one_ne_zero he

theorem exact_left_plane_wave_trace (z : ℂ) (x a : ℝ) :
    leftTrace z (fun t => Complex.exp (z*(t:ℂ)))
      (fun t => z*Complex.exp (z*(t:ℂ))) x a = 0 := by
  simp [leftTrace]

end RWZ.GreenKernel.WholeLineControls

#print axioms RWZ.GreenKernel.WholeLineControls.unit_interval_exhaustion
#print axioms RWZ.GreenKernel.WholeLineControls.unit_interval_wrong_zero_limit
