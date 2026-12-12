import RWZ.PhysicalQNMModel
import RWZ.PhysicalIncidenceProjectorIncidence
import Mathlib.Data.Real.Pi.Bounds

namespace RWZ.PhysicalQNM
open Real Complex Set Filter Metric
open scoped Topology

theorem height_clearance : (1/32:ℝ) < height := by
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
  norm_num at hl
  unfold height
  apply (lt_div_iff₀ (by positivity : 0 < 4*π)).mpr
  nlinarith [Real.pi_pos,Real.pi_lt_four]

theorem radius_clearance : radius < 1/32 := by
  unfold radius
  apply (div_lt_div_iff₀ (by positivity : 0 < 64*π) (by norm_num : (0:ℝ)<32)).mpr
  nlinarith [Real.pi_gt_three]

theorem center_disk_plus_bank (n : ℕ) (s : ℂ) (hs : s ∈ closedBall (center n) radius) :
    s.im < 0 ∧ 0 < (I*s).re ∧ 0 < (ExteriorJost.damping s 1).re ∧ HorizonNonresonant s := by
  have hh := (Complex.abs_im_le_norm (s-center n)).trans
    (show ‖s-center n‖ ≤ radius by simpa only [mem_closedBall,dist_eq_norm] using hs)
  have hi : (s-center n).im = s.im+height := by simp [center]
  rw [hi] at hh
  have hneg : s.im < 0 := by linarith [abs_le.mp hh,height_clearance,radius_clearance]
  refine ⟨hneg,?_,?_,?_⟩
  · simpa only [Complex.mul_re,I_re,I_im,zero_mul,one_mul,zero_sub] using neg_pos.mpr hneg
  · simpa [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using neg_pos.mpr hneg
  · intro m _ hm
    have he := congrArg Complex.im hm
    norm_num at he
    linarith

theorem center_disk_contained (n : ℕ) (s : ℂ) (hs : s ∈ closedBall (center n) radius) :
    s ∈ closedBall (-(realCenter n:ℂ)) (height+2) := by
  have he : s+(realCenter n:ℂ) = (s-center n)-I*(height:ℂ) := by unfold center; ring
  have hd : ‖s-center n‖ ≤ radius := by simpa only [mem_closedBall,dist_eq_norm] using hs
  have hp : 0 < height := lt_trans (by norm_num) height_clearance
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,he]
  calc
    _ ≤ ‖s-center n‖+‖I*(height:ℂ)‖ := norm_sub_le _ _
    _ ≤ radius+height := by
      rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact add_le_add_right hd _
    _ ≤ height+2 := by linarith [radius_clearance]

theorem regularizer_nonzero (s : ℂ) (hs : s.im < 0) : PhysicalIncidenceProjector.factor s ≠ 0 := by
  have he : ‖Complex.exp (-4*(π:ℂ)*I*s)‖ < 1 := by
    rw [Complex.norm_exp,Real.exp_lt_one_iff]
    have hh : (-4*(π:ℂ)*I*s).re = 4*π*s.im := by simp [Complex.mul_re,Complex.mul_im]
    rw [hh]
    exact mul_neg_of_pos_of_neg (by positivity) hs
  intro h
  have hx : Complex.exp (-4*(π:ℂ)*I*s) = 1 := (sub_eq_zero.mp h).symm
  rw [hx,norm_one] at he
  linarith

/-- Actual zero dictionary with every bank/nonresonance/factor guard
discharged by the proved QNM disk geometry. No root existence is asserted. -/
theorem actual_zero_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ)
    (hR : PhysicalIncidenceProjector.threshold .axial ell (height+2) ≤ realCenter n)
    (s : ℂ) (hs : s ∈ closedBall (center n) radius) :
    PhysicalIncidenceProjector.hatA .axial ell hell (height+2) (realCenter n) 1 s = 0 ↔
      PhysicalIncidence.Ainc .axial ell hell 1 s = 0 := by
  have hg := center_disk_plus_bank n s hs
  have ha : 0 < height+2 := by linarith [height_clearance]
  rw [PhysicalIncidenceProjector.hatA_ordinary_overlap .axial ell hell ha hR (Or.inl rfl)
    (center_disk_contained n s hs) hg.2.2.2 hg.2.2.1.le]
  exact mul_eq_zero.trans (or_iff_right (regularizer_nonzero s hg.1))

end RWZ.PhysicalQNM
