import RWZ.PhysicalBesselBranch
import RWZ.ExteriorInverseBranch

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_bessel_upper_radial_log (ρ : ℂ) (hρ : 0 < ρ.im) :
    exteriorComplexTortoise ρ = physicalOriginPhase ρ+(π:ℂ)*Complex.I := by
  have hz : (1-ρ).im < 0 := by simp only [Complex.sub_im,Complex.one_im]; linarith
  have hl : Complex.log (ρ-1) = Complex.log (1-ρ)+(π:ℂ)*Complex.I := by
    rw [show ρ-1 = -(1-ρ) by ring]
    apply Complex.ext
    · simp [Complex.log_re,norm_sub_rev]
    · simp only [Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg hz,
        Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
  rw [exteriorComplexTortoise,physicalOriginPhase,hl]
  ring

theorem physical_bessel_lower_radial_log (ρ : ℂ) (hρ : ρ.im < 0) :
    exteriorComplexTortoise ρ = physicalOriginPhase ρ-(π:ℂ)*Complex.I := by
  have hz : 0 < (1-ρ).im := by simp only [Complex.sub_im,Complex.one_im]; linarith
  have hl : Complex.log (ρ-1) = Complex.log (1-ρ)-(π:ℂ)*Complex.I := by
    rw [show ρ-1 = -(1-ρ) by ring]
    apply Complex.ext
    · simp [Complex.log_re,norm_sub_rev]
    · simp only [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz,
        Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
  rw [exteriorComplexTortoise,physicalOriginPhase,hl]
  ring

theorem physical_bessel_actual_exterior_branch : ∃ η : ℝ, 0 < η ∧
    ∀ w : ℂ, ‖w‖ < η → w ≠ 0 → ‖w‖/2 ≤ w.im → (w^2).re < 0 →
      physicalOriginInverse w = exteriorComplexRho ((π:ℂ)*Complex.I-w^2/2) := by
  have he : ∀ᶠ w : ℂ in 𝓝 0, ‖physicalOriginInverse w-w‖ ≤ ‖w‖/8 ∧
      physicalOriginPhase (physicalOriginInverse w) = -w^2/2 :=
    physical_bessel_inverse_linear_error.and physical_origin_inverse_phase
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨η,hη,?_⟩
  intro w hw hw0 hcone hre
  have hs := h (by simpa only [dist_zero_right] using hw)
  have hi : 0 < (physicalOriginInverse w).im := by
    have hbound := Complex.im_le_norm (w-physicalOriginInverse w)
    rw [Complex.sub_im,norm_sub_rev] at hbound
    have hn := norm_pos_iff.mpr hw0
    linarith [hs.1]
  have hX : 0 < ((π:ℂ)*Complex.I-w^2/2).re := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,Complex.div_ofNat_re]
    linarith
  apply exterior_complex_unique _ _ hX
  · change 0 < (physicalOriginInverse w-1).re ∨ (physicalOriginInverse w-1).im ≠ 0
    right
    simpa only [Complex.sub_im,Complex.one_im,sub_zero] using ne_of_gt hi
  · rw [physical_bessel_upper_radial_log _ hi,hs.2]
    ring

end RWZ
