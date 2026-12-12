import RWZ.ExteriorCollarCAS

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Metric Complex
open scoped Topology

noncomputable def farHeight : ℝ := Classical.choose exterior_far_vertical_cone

theorem far_height_large : 8 < farHeight := (Classical.choose_spec exterior_far_vertical_cone).1
theorem far_height_cone (X : ℂ) (hX : farHeight ≤ |X.im|) (hcone : |X.re| ≤ |X.im|/2) :
    X ∈ exteriorFarDomain := (Classical.choose_spec exterior_far_vertical_cone).2 X hX hcone

def RayAdmissible (h B eta sig : ℝ) : Prop :=
  |h| ≤ 1 ∧ farHeight ≤ B ∧ |eta| ≤ 1/4 ∧ (sig = 1 ∨ sig = -1)

theorem admissible_height {h B eta sig : ℝ} (ha : RayAdmissible h B eta sig) : 8 < B :=
  far_height_large.trans_le ha.2.1

theorem point_abs_im {h B eta sig t : ℝ} (hsig : sig = 1 ∨ sig = -1) (hBt : 0 ≤ B+t) :
    |(point h B eta sig t).im| = B+t := by
  rw [point_im,abs_mul]
  rcases hsig with rfl|rfl <;> simp only [abs_one,abs_neg,one_mul,abs_of_nonneg hBt]

/-- The actual tilted tail lies on the already constructed far Log
sheet even after its real part becomes negative. -/
theorem point_far_domain {h B eta sig t : ℝ} (ha : RayAdmissible h B eta sig) (ht : 0 ≤ t) :
    point h B eta sig t ∈ exteriorFarDomain := by
  have hB := admissible_height ha
  have hBt : 0 ≤ B+t := by linarith
  apply far_height_cone
  · rw [point_abs_im ha.2.2.2 hBt]
    linarith [ha.2.1]
  · rw [point_re,point_abs_im ha.2.2.2 hBt]
    have he : |h+eta*t| ≤ |h|+|eta| * t := by
      simpa only [abs_mul,abs_of_nonneg ht] using abs_add_le h (eta*t)
    have hm := mul_le_mul_of_nonneg_right ha.2.2.1 ht
    linarith [ha.1]

theorem point_norm_lower {h B eta sig t : ℝ} (ha : RayAdmissible h B eta sig) (ht : 0 ≤ t) :
    B+t ≤ ‖point h B eta sig t‖ := by
  have hh := Complex.abs_im_le_norm (point h B eta sig t)
  rwa [point_abs_im ha.2.2.2 (by linarith [admissible_height ha])] at hh

theorem speed_norm_lower (eta : ℝ) {sig : ℝ} (hsig : sig = 1 ∨ sig = -1) :
    1 ≤ ‖speed eta sig‖ := by
  have hh := Complex.abs_im_le_norm (speed eta sig)
  rw [speed_im] at hh
  rcases hsig with rfl|rfl <;> simpa only [abs_one,abs_neg] using hh

theorem speed_norm_upper {eta sig : ℝ} (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    ‖speed eta sig‖ ≤ 2 := by
  change ‖(eta:ℂ)+(sig:ℂ)*Complex.I‖ ≤ 2
  have hh := norm_add_le (eta:ℂ) ((sig:ℂ)*Complex.I)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  rcases hsig with rfl|rfl <;> norm_num only [abs_one,abs_neg] at hh <;> linarith

theorem vertical_speed (sig : ℝ) : speed 0 sig = ExteriorJost.speed sig := by
  simp only [speed,Complex.ofReal_zero,zero_add,ExteriorJost.speed]

end RWZ.ExteriorCollar
