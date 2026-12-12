import RWZ.GoodCircles
import RWZ.HorizonSplitResidueWronskian

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- A left-half-plane circle's fixed imaginary strip lies in a fixed-width
disk about its negative-real endpoint. This is geometry, not matching. -/
theorem left_circle_near_cut_distance (s : ℂ) (hs : s.re≤0) :
    ‖s+(‖s‖:ℂ)‖≤2*|s.im| := by
  have hsq : ‖s‖^2=s.re^2+s.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hn : 0≤‖s‖+s.re := by
    have hr := Complex.abs_re_le_norm s
    rw [abs_of_nonpos hs] at hr
    linarith
  have hb : ‖s‖+s.re≤|s.im| := by
    have hp : s.re*(‖s‖+s.re)≤0 := mul_nonpos_of_nonpos_of_nonneg hs hn
    nlinarith only [hsq,hp,hn,abs_nonneg s.im,sq_abs s.im]
  have he : s+(‖s‖:ℂ)=((‖s‖+s.re:ℝ):ℂ)+Complex.I*(s.im:ℂ) := by
    apply Complex.ext <;> simp [add_comm]
  rw [he]
  calc
    _≤‖((‖s‖+s.re:ℝ):ℂ)‖+‖Complex.I*(s.im:ℂ)‖ := norm_add_le _ _
    _=(‖s‖+s.re)+|s.im| := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,norm_mul,
        Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
    _≤_ := by linarith only [hb]

theorem left_circle_near_cut_fixed_disk {s : ℂ} {R B : ℝ}
    (hs : s.re≤0) (hR : ‖s‖=R) (hB : |s.im|≤B) :
    s∈closedBall (-(R:ℂ)) (2*B) := by
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,←hR]
  exact (left_circle_near_cut_distance s hs).trans (by linarith only [hB])

theorem good_circle_horizon_lattice_distance (n m : ℕ) {s : ℂ}
    (hs : ‖s‖=goodRadius n) : 1/8≤‖s+(m:ℂ)/2‖ := by
  apply (good_radius_lattice_clearance n m).trans
  have hh := abs_norm_sub_norm_le s (-(m:ℂ)/2)
  simpa only [hs,norm_div,norm_neg,Complex.norm_natCast,Complex.norm_ofNat,
    neg_div,sub_neg_eq_add] using hh

theorem good_circle_horizon_nonresonant (n : ℕ) {s : ℂ}
    (hs : ‖s‖=goodRadius n) : HorizonNonresonant s := by
  intro m _ hz
  have hc := good_circle_horizon_lattice_distance n m hs
  have he : s+(m:ℂ)/2=0 := by linear_combination (1/2:ℂ)*hz
  rw [he,norm_zero] at hc
  norm_num at hc

theorem common_circle_control_left_endpoint (R : ℝ) :
    ((-(R:ℂ))+(R:ℂ))=0 := by ring

theorem common_circle_control_left_condition_needed :
    ¬ ‖(1:ℂ)+(‖(1:ℂ)‖:ℂ)‖≤2*|(1:ℂ).im| := by norm_num

end RWZ
