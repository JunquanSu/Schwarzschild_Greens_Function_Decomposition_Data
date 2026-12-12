import RWZ.NonLatticeCutPoleFarFamily
import RWZ.NegativeRadialJostHorizontal

namespace RWZ.NonLatticeCutPole.Far
open Set MeasureTheory Filter Complex NegativeRadialJost
open scoped Topology

theorem weighted_phase_bound {β : ℝ} (hβ : 0≤β) {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    ‖Complex.exp ((β:ℂ)*phase (r-(t:ℂ)))‖≤‖Complex.exp ((β:ℂ)*phase r)‖ := by
  have h := damping_bound hβ hr ht
  rw [damping_phase_ratio β r t,norm_div] at h
  have hp : 0<‖Complex.exp ((β:ℂ)*phase r)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  simpa only [one_mul] using (div_le_iff₀ hp).mp h

end RWZ.NonLatticeCutPole.Far
