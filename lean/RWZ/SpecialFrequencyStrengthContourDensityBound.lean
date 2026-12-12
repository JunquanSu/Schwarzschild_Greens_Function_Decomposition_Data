import RWZ.SpecialFrequencyStrengthContourCircle
import RWZ.SpecialFrequencyStrengthContourPathGeometry

namespace RWZ
open Set Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 1800000

theorem strength_contour_density_envelope {r:ℂ} (h0:r≠0) (h1:r-1≠0) :
    strengthDerivativeDensity r=Complex.exp (8*r)*r*(r-1)^7*(coR r⁻¹ (r-1)⁻¹)^2 := by
  rw [co_numerator_identity r h0 h1,strengthDerivativeDensity]
  field_simp [h0,h1]
  <;> ring

/-- The actual density grows at most as |rho|^8 times its exponential
in every large radial direction. The constant is derived from the actual
finite envelope on a compact inverse-variable polydisk. -/
theorem strength_contour_density_large_bound :
    ∃ C:ℝ, 0<C ∧ ∀r:ℂ, 2≤‖r‖ →
      ‖strengthDerivativeDensity r‖≤C*‖r‖^8*Real.exp (8*r.re) := by
  let K : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1)
  obtain ⟨B,hB⟩ := hK.bddAbove_image co_r_continuous.norm.continuousOn
  let M := 1+max 0 B
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨128*M^2,by positivity,?_⟩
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
  have hR : ‖coR r⁻¹ (r-1)⁻¹‖≤M := by
    have hh := hB ⟨(r⁻¹,(r-1)⁻¹),⟨hu,hv⟩,rfl⟩
    dsimp [M]
    linarith [le_max_right (0:ℝ) B]
  have hdelta : ‖r-1‖≤2*‖r‖ := by
    have hh := norm_sub_le r (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  rw [strength_contour_density_envelope h0 h1]
  simp only [norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  calc
    _ ≤ Real.exp (8*r.re)*‖r‖*(2*‖r‖)^7*M^2 := by gcongr <;> norm_num
    _ = 128*M^2*‖r‖^8*Real.exp (8*r.re) := by ring

end RWZ
