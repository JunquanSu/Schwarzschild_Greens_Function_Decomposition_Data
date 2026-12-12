import RWZ.ExteriorCollarBounds

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex

def spatialDomain (sig : ℝ) : Set ℂ := {X | 0 < X.re ∧ farHeight < sig*X.im}

theorem spatial_domain_open (sig : ℝ) : IsOpen (spatialDomain sig) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))

noncomputable def forwardPoint (X : ℂ) (eta sig t : ℝ) : ℂ := X+speed eta sig*(t:ℂ)

theorem forward_re (X : ℂ) (eta sig t : ℝ) :
    (forwardPoint X eta sig t).re = X.re+eta*t := by simp [forwardPoint,Complex.mul_re,speed_re]
theorem forward_im (X : ℂ) (eta sig t : ℝ) :
    (forwardPoint X eta sig t).im = X.im+sig*t := by simp [forwardPoint,Complex.mul_im,speed_im]

theorem forward_abs_im {X : ℂ} {eta sig t : ℝ} (hX : X ∈ spatialDomain sig)
    (hsig : sig = 1 ∨ sig = -1) (ht : 0 ≤ t) :
    |(forwardPoint X eta sig t).im| = sig*X.im+t := by
  have hheight := hX.2
  have hh := far_height_large
  rw [forward_im]
  rcases hsig with rfl|rfl
  · rw [one_mul] at hheight ⊢
    rw [one_mul,abs_of_pos (by linarith)]
  · norm_num only [neg_mul,one_mul] at hheight ⊢
    rw [abs_of_neg (by linarith)]
    ring

theorem forward_negative_far {X : ℂ} {eta sig t : ℝ} (hX : X ∈ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (ht : 0 ≤ t)
    (hr : (forwardPoint X eta sig t).re ≤ 0) :
    forwardPoint X eta sig t ∈ exteriorFarDomain := by
  have him := forward_abs_im hX hsig ht (eta := eta)
  apply far_height_cone
  · rw [him]
    linarith [hX.2]
  · rw [abs_of_nonpos hr,him,forward_re]
    have hm := mul_le_mul_of_nonneg_right (abs_le.mp heta).1 ht
    have hh := far_height_large
    nlinarith [hX.1,hX.2]

theorem forward_domain {X : ℂ} {eta sig t : ℝ} (hX : X ∈ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (ht : 0 ≤ t) :
    forwardPoint X eta sig t ∈ exteriorAnalyticDomain := by
  by_cases hr : 0 < (forwardPoint X eta sig t).re
  · exact Or.inl hr
  · exact Or.inr (forward_negative_far hX heta hsig ht (not_lt.mp hr))

theorem forward_large_far {X : ℂ} {eta sig t R : ℝ}
    (hX : X ∈ spatialDomain sig) (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1)
    (ht : 0 ≤ t)
    (hR : ∀ Y : ℂ, 0 ≤ Y.re → R ≤ ‖Y‖ → Y ∈ exteriorFarDomain)
    (hn : R ≤ ‖forwardPoint X eta sig t‖) :
    forwardPoint X eta sig t ∈ exteriorFarDomain := by
  by_cases hr : 0 ≤ (forwardPoint X eta sig t).re
  · exact hR _ hr hn
  · exact forward_negative_far hX heta hsig ht (not_le.mp hr).le

theorem forward_difference (X : ℂ) (eta : ℝ) {sig : ℝ}
    (hsig : sig = 1 ∨ sig = -1) (t : ℝ) :
    |t| ≤ ‖forwardPoint X eta sig t-X‖ := by
  rw [forwardPoint,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg t) (speed_norm_lower eta hsig)

end RWZ.ExteriorCollar
