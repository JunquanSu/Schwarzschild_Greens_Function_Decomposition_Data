import RWZ.ExteriorInverseBranch
import RWZ.LambertQuadratic

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

/-- Finite vertical strips have a compact radial image. Crucially this
does NOT assume Re rho>0: negative radial real parts are handled by the
actual principal-log equation and its sublinear logarithm. -/
theorem exterior_inverse_compact_image (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ X : ℂ, 0 < X.re → X.re ≤ 1 → |X.im| ≤ B →
      ‖exteriorComplexRho X‖ ≤ M := by
  obtain ⟨R,hR,hlog⟩ := exterior_far_log_threshold
  let M := max R (2*(B+Real.pi+2))
  refine ⟨M,by dsimp [M]; linarith [le_max_left R (2*(B+Real.pi+2))],?_⟩
  intro X hXp hX1 hXi
  let ρ := exteriorComplexRho X
  have hi := (exterior_complex_inverse X hXp).2
  have hreal : ρ.re+Real.log ‖ρ-1‖ = X.re := by
    simpa only [exterior_tortoise_re] using congrArg Complex.re hi
  have himag : ρ.im+Complex.arg (ρ-1) = X.im := by
    simpa only [exterior_tortoise_im] using congrArg Complex.im hi
  have hb : |ρ.im| ≤ B+Real.pi := by
    calc
      _ = |X.im-Complex.arg (ρ-1)| := by congr 1; linarith
      _ ≤ |X.im|+|Complex.arg (ρ-1)| := by simpa only [abs_neg,sub_eq_add_neg] using abs_add_le X.im (-Complex.arg (ρ-1))
      _ ≤ _ := add_le_add hXi (Complex.abs_arg_le_pi _)
  by_contra hnM
  have hn : M < ‖ρ‖ := not_le.mp hnM
  have hnR : R < ‖ρ‖ := lt_of_le_of_lt (le_max_left _ _) hn
  have hnB : 2*(B+Real.pi+2) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) hn
  have hn8 : 8 < ‖ρ‖ := hR.trans hnR
  have hlower : 1 ≤ ‖ρ-1‖ := by
    have hh := norm_sub_norm_le ρ (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  have hu : ‖ρ-1‖ ≤ 2*‖ρ‖ := by
    have hh := norm_sub_le ρ (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  have ha : ρ.re ≤ 1 := by linarith [Real.log_nonneg hlower]
  have han : ρ.re ≤ 0 := by
    by_contra h
    have hp := lt_of_not_ge h
    have hh := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos hp] at hh
    linarith [Real.pi_pos]
  have hneg : ρ.re ≤ B+Real.pi-‖ρ‖ := by
    have hh := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_nonpos han] at hh
    linarith
  have hl : Real.log ‖ρ-1‖ ≤ ‖ρ‖/8 := by
    have hh := Real.log_le_log (by linarith : 0 < ‖ρ-1‖) hu
    have ht := hlog ‖ρ‖ hnR.le
    linarith [Real.pi_pos]
  linarith

theorem exterior_tortoise_exp {ρ : ℂ} (hρ : ρ-1 ∈ Complex.slitPlane) :
    Complex.exp (exteriorComplexTortoise ρ) = (ρ-1)*Complex.exp ρ := by
  rw [exteriorComplexTortoise,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hρ)]
  ring

theorem exterior_complex_exp_inverse (X : ℂ) (hX : 0 < X.re) :
    (exteriorComplexRho X-1)*Complex.exp (exteriorComplexRho X) = Complex.exp X := by
  have hi := exterior_complex_inverse X hX
  rw [←exterior_tortoise_exp hi.1,hi.2]

/-- Exact source exclusion of the extra Zerilli radial pole. -/
theorem exterior_negative_radial_exp {c : ℝ} (hc : 0 < c) :
    ‖(-(c:ℂ)-1)*Complex.exp (-(c:ℂ))‖ < 1 := by
  have hexp : 1+c < Real.exp c := by linarith [Real.add_one_lt_exp hc.ne']
  have he : ‖(-(c:ℂ)-1)*Complex.exp (-(c:ℂ))‖ = (1+c)*Real.exp (-c) := by
    rw [norm_mul,Complex.norm_exp]
    have hnorm : ‖-(c:ℂ)-1‖ = 1+c := by
      rw [show -(c:ℂ)-1 = ((-c-1:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    rw [hnorm]
    simp
  rw [he,Real.exp_neg,←div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos c)).mpr hexp

def exteriorRadialCompact (M : ℝ) : Set ℂ :=
  closedBall 0 M ∩ {ρ | 1 ≤ ‖(ρ-1)*Complex.exp ρ‖}

theorem exterior_radial_compact (M : ℝ) : IsCompact (exteriorRadialCompact M) :=
  (isCompact_closedBall (0:ℂ) M).inter_right (isClosed_le continuous_const (by fun_prop))

theorem exterior_radial_compact_zero {M : ℝ} (hM : 0 ≤ M) : (0:ℂ) ∈ exteriorRadialCompact M := by
  constructor
  · simpa using hM
  · norm_num

theorem exterior_radial_compact_z_excluded {lam : ℝ} (hlam : 0 < lam) {M : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ exteriorRadialCompact M) : 2*(lam:ℂ)*ρ+3 ≠ 0 := by
  intro he
  let c := 3/(2*lam)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : (2:ℂ)*(lam:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hlam.ne')
  have hr : ρ = -(c:ℂ) := by
    dsimp [c]
    push_cast
    rw [←neg_div]
    apply (eq_div_iff hd).mpr
    linear_combination he
  have hh := hρ.2
  rw [hr] at hh
  exact (not_lt_of_ge hh) (exterior_negative_radial_exp hc)

theorem exterior_radial_compact_z_gap {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ exteriorRadialCompact M, δ ≤ ‖2*(lam:ℂ)*ρ+3‖ := by
  exact (exterior_radial_compact M).exists_forall_le'
    (f := fun ρ : ℂ => ‖2*(lam:ℂ)*ρ+3‖) (by fun_prop)
    (fun ρ hρ => norm_pos_iff.mpr (exterior_radial_compact_z_excluded hlam hρ))

end RWZ
