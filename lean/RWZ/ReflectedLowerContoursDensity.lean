import RWZ.ReflectedLowerContoursIntegral
import RWZ.CommonCirclePhysicalControls

namespace RWZ.ReflectedLowerContours
open Set Filter Metric Real Complex MeasureTheory ExteriorJost
open scoped Topology

noncomputable def rightDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (rightDirectArcS (-1) n θ*(T:ℂ))*
    rightKernel p ell hell (rightDirectArcBank (rightDirectArcK (-1) n θ))
      (rightDirectArcS (-1) n θ) X Y*rightDirectArcS (-1) n θ

noncomputable def leftDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (rightDirectArcS (-1) n θ*(T:ℂ))*
    leftKernel p ell hell (rightDirectArcBank (rightDirectArcK (-1) n θ))
      (rightDirectArcS (-1) n θ) X Y*rightDirectArcS (-1) n θ

/-- The two frozen lower semicircle parameterizations are literally the
same geometric path and carry the same source/Jacobian factor. -/
theorem lower_parameter (n : ℕ) (θ : ℝ) :
    -horizonLowerParameter n θ=rightDirectArcS (-1) n θ := by
  unfold horizonLowerParameter horizonLowerFrequency rightDirectArcS rightDirectArcK goodRadius
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
  ring

theorem left_direct_density (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y θ : ℝ) :
    horizonLowerDirectDensity (horizonArcExpansion p ell hell) n T X Y θ=
      Complex.exp (rightDirectArcS (-1) n θ*(T:ℂ))*
        horizonDirectSplit (horizonArcExpansion p ell hell) (rightDirectArcS (-1) n θ) X Y*
          rightDirectArcS (-1) n θ := by
  unfold horizonLowerDirectDensity
  rw [lower_parameter]

/-- Nonzero denominators come from the frozen ACTUAL common-circle
theorem on BOTH banks, not from totalized field inversion at zero. -/
theorem actual_lower_W_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∀ᶠ n : ℕ in atTop, ∀θ∈Icc (0:ℝ) Real.pi,
      ContinuedUP.fullW p ell hell (rightDirectArcBank (rightDirectArcK (-1) n θ))
        (rightDirectArcS (-1) n θ)≠0 := by
  obtain ⟨_C,_hC,hb⟩ := actual_RWZ_full_green_lower_circles p ell hell
  filter_upwards [hb] with n hn
  intro θ hθ
  have him : (rightDirectArcK (-1) n θ).im≤0 := by
    rw [full_lower_k_im]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (good_radius_positive n).le)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hd : 0≤rightDirectArcBank (rightDirectArcK (-1) n θ)*(rightDirectArcK (-1) n θ).re := by
    simpa only [right_direct_arc_damping_re] using
      right_direct_arc_bank_damping (rightDirectArcK (-1) n θ)
  exact (hn _ _ (right_direct_arc_bank_direction _) him hd (full_lower_k_norm n θ) 0 0).1

theorem right_density_full_sub_direct (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : 0<X) (hY : 0<Y) :
    ∀ᶠ n : ℕ in atTop, ∀θ∈Icc (0:ℝ) Real.pi,
      rightDensity p ell hell n T X Y θ=fullLowerDensity p ell hell n T X Y θ-
        rightDirectArcDensity p ell (-1) n T X Y θ := by
  filter_upwards [actual_lower_W_nonzero p ell hell] with n hn
  intro θ hθ
  have hs0 : rightDirectArcS (-1) n θ≠0 := norm_pos_iff.mp (by
    rw [right_direct_arc_s_norm]; exact good_radius_positive n)
  have hd := right_direct_arc_bank_damping (rightDirectArcK (-1) n θ)
  have he := right_eq_full_sub_direct p ell hell (right_direct_arc_bank_direction _) hs0 hd
    (hn θ hθ) hX hY
  unfold rightDensity fullLowerDensity fullLowerBranchDensity rightDirectArcDensity rightDirectArcBranchDensity
  rw [he]
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_mul]
  ring

theorem left_density_full_sub_direct (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀θ∈Icc (0:ℝ) Real.pi,
      leftDensity p ell hell n T X Y θ=fullLowerDensity p ell hell n T X Y θ-
        horizonLowerDirectDensity (horizonArcExpansion p ell hell) n T X Y θ := by
  filter_upwards [actual_lower_W_nonzero p ell hell] with n hn
  intro θ hθ
  have hs := right_direct_arc_s_norm (-1) n θ
  have hs0 : rightDirectArcS (-1) n θ≠0 := norm_pos_iff.mp (by rw [hs]; exact good_radius_positive n)
  have he := left_eq_full_sub_direct p ell hell _ hs0
    (good_circle_horizon_nonresonant n hs)
    (good_circle_horizon_nonresonant n (by simpa only [norm_neg] using hs)) (hn θ hθ) X Y
  unfold leftDensity fullLowerDensity fullLowerBranchDensity
  rw [left_direct_density,he]
  ring

end RWZ.ReflectedLowerContours
