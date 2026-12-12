import RWZ.HorizonArcMajorant
import RWZ.GoodCircles
import RWZ.HorizonSplitResidue

namespace RWZ
open Real Filter

/-- Only the exact radial lattice-clearance theorem from GoodCircles is used;
no incidence/Bessel/global-matching estimate is a premise. -/
theorem horizon_arc_circle_clearance (j : ℕ) (s : ℂ) (hs : ‖s‖ = goodRadius j)
    (m : ℕ) : (1/4:ℝ) ≤ ‖(m:ℂ)+2*s‖ := by
  have h := abs_norm_sub_norm_le s (-(m:ℂ)/2)
  have hnorm : ‖-(m:ℂ)/2‖ = (m:ℝ)/2 := by simp [norm_div]
  rw [hs,hnorm] at h
  have he : s-(-(m:ℂ)/2) = s+(m:ℂ)/2 := by ring
  rw [he] at h
  have hlow := (good_radius_lattice_clearance j m).trans h
  rw [show (m:ℂ)+2*s = 2*(s+(m:ℂ)/2) by ring,norm_mul]
  norm_num only [Complex.norm_ofNat]
  linarith

theorem horizon_arc_circle_nonzero (j : ℕ) (s : ℂ) (hs : ‖s‖ = goodRadius j) : s ≠ 0 := by
  intro h
  rw [h,norm_zero] at hs
  exact (ne_of_gt (good_radius_positive j)) hs.symm

theorem horizon_arc_circle_nonresonant (j : ℕ) (s : ℂ) (hs : ‖s‖ = goodRadius j) :
    HorizonNonresonant s ∧ HorizonNonresonant (-s) := by
  constructor
  · intro m hm he
    have hh := horizon_arc_circle_clearance j s hs m
    rw [he,norm_zero] at hh
    norm_num at hh
  · intro m hm he
    have hh := horizon_arc_circle_clearance j (-s) (by simpa only [norm_neg] using hs) m
    rw [he,norm_zero] at hh
    norm_num at hh

/-- The verified uniform majorant holds on every complete shifted circle. -/
theorem horizon_arc_circle_majorant (w : ℕ → ℂ) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hw : ∀ m, ‖w m‖ ≤ C*R^m) (p : ℕ) (hp : C ≤ (1/4:ℝ)*((p:ℝ)+1))
    (j : ℕ) (s : ℂ) (hs : ‖s‖ = goodRadius j) :
    ∀ m, ‖physicalFrobeniusCoeff w s m‖ ≤ R^m*((m+p).choose p:ℝ) :=
  horizon_arc_coefficient_majorant w s hC hR (by norm_num) hw
    (fun m _ => horizon_arc_circle_clearance j s hs m) p hp

end RWZ
