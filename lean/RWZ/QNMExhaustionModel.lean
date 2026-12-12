import RWZ.PhysicalQNMZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace RWZ.QNMExhaustion
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- The integer from exp periodicity is forced by the physical lower
frequency half-plane, not chosen by resetting a logarithm branch. -/
theorem small_model_near_center {s : ℂ} (hs : s.re≤0)
    (hm : ‖PhysicalQNM.model s‖≤1/64) :
    ∃ n : ℕ, s∈closedBall (PhysicalQNM.center n) PhysicalQNM.radius := by
  let q : ℂ := -3*Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s)
  have hq : q≠0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hqmodel : q-1= -PhysicalQNM.model s := by unfold q PhysicalQNM.model;ring
  have hqn : ‖q-1‖≤1/64 := by rw [hqmodel,norm_neg];exact hm
  have hlog : ‖Complex.log q‖≤(3/2:ℝ)*(1/64) := by
    have h := Complex.norm_log_one_add_half_le_self (z:=q-1) (by linarith)
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left hqn (by norm_num))
  let ζ : ℂ := (Real.log 3:ℂ)+(Real.pi:ℂ)*Complex.I-4*(Real.pi:ℂ)*Complex.I*s
  have he : Complex.exp ζ=q := by
    unfold ζ q
    rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_add,Complex.exp_pi_mul_I,
      ←Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ)<3)]
    norm_num
  obtain ⟨m,hmphase⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (he.trans (Complex.exp_log hq).symm)
  have hζim : ζ.im=Real.pi-4*Real.pi*s.re := by
    dsimp [ζ]
    ring
  have hphaseim : Real.pi-4*Real.pi*s.re=(Complex.log q).im+(m:ℝ)*(2*Real.pi) := by
    have h := congrArg Complex.im hmphase
    rw [hζim] at h
    simpa [Complex.mul_re,Complex.mul_im] using h
  have hmi : 1≤m := by
    by_contra! hh
    have hm0Z : m≤0 := by omega
    have hm0 : (m:ℝ)≤0 := by exact_mod_cast hm0Z
    have hi := Complex.im_le_norm (Complex.log q)
    nlinarith [Real.pi_gt_three]
  let n := m.toNat-1
  have hmn : (n:ℤ)+1=m := by
    have hx : (m.toNat:ℤ)=m := Int.toNat_of_nonneg (by omega)
    dsimp [n]
    omega
  have hmc : (m:ℂ)=(n:ℂ)+1 := by exact_mod_cast hmn.symm
  have hlinear : -4*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n)=Complex.log q := by
    rw [hmc] at hmphase
    have hc := PhysicalQNM.center_phase n
    dsimp [ζ] at hmphase
    linear_combination hmphase-hc
  have hn : 4*Real.pi*‖s-PhysicalQNM.center n‖=‖Complex.log q‖ := by
    have h := congrArg norm hlinear
    rw [norm_mul] at h
    have hc : ‖-4*(Real.pi:ℂ)*Complex.I‖=4*Real.pi := by
      rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      norm_num
    rwa [hc] at h
  refine ⟨n,?_⟩
  rw [mem_closedBall,dist_eq_norm]
  unfold PhysicalQNM.radius
  apply (le_div_iff₀ (by positivity : 0<64*Real.pi)).mpr
  nlinarith only [hn,hlog]

end RWZ.QNMExhaustion
