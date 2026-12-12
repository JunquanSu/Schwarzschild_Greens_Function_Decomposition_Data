import RWZ.GeneralASStokesContourDensity

namespace RWZ
open Set Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 1800000

theorem gasc_density_large_bound (ell:ℕ) (hell:2≤ell) :
    ∃ C:ℝ, 0<C ∧ ∀r:ℂ, 2≤‖r‖ →
      ‖gascDensity ell r‖≤C*‖r‖^removableASIndex ell*Real.exp ((removableASIndex ell:ℝ)*r.re) := by
  let K : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1)
  obtain ⟨B,hB⟩ := hK.bddAbove_image (as_outgoing_r_continuous (multipoleL ell-2) (removableASIndex ell)).norm.continuousOn
  let M := 1+max 0 B
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨(2:ℝ)^(removableASIndex ell-1)*M^2,by positivity,?_⟩
  intro r hr
  have h0 : r≠0 := norm_pos_iff.mp (by linarith)
  have hd : 1≤‖r-1‖ := by
    have hh := norm_sub_norm_le r (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  have h1 : r-1≠0 := norm_pos_iff.mp (by linarith)
  have hu : r⁻¹∈closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_eq_norm,sub_zero,norm_inv]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hv : (r-1)⁻¹∈closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_eq_norm,sub_zero,norm_inv]
    exact inv_le_one_of_one_le₀ hd
  have hR : ‖asOutgoingR (multipoleL ell-2) (removableASIndex ell) r⁻¹ (r-1)⁻¹‖≤M := by
    have hh := hB ⟨(r⁻¹,(r-1)⁻¹),⟨hu,hv⟩,rfl⟩
    dsimp [M]
    linarith [le_max_right (0:ℝ) B]
  have hdelta : ‖r-1‖≤2*‖r‖ := by
    have hh := norm_sub_le r (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  rw [gascDensity]
  simp only [norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  calc
    _ ≤ Real.exp ((removableASIndex ell:ℝ)*r.re)*‖r‖*(2*‖r‖)^(removableASIndex ell-1)*M^2 := by gcongr <;> norm_num
    _ = (2:ℝ)^(removableASIndex ell-1)*M^2*‖r‖^removableASIndex ell*Real.exp ((removableASIndex ell:ℝ)*r.re) := by
      have hp : ‖r‖^removableASIndex ell=‖r‖*‖r‖^(removableASIndex ell-1) := by
        have hi : removableASIndex ell=(removableASIndex ell-1)+1 := by
          have hn := removable_as_index_positive ell hell; omega
        conv_lhs => rw [hi,pow_succ']
      rw [hp,mul_pow]
      ring


end RWZ
