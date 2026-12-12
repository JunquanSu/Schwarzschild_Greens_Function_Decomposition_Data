import RWZ.LowFrequencyBranchFirstFarGeometry

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter ExteriorJost
open scoped Topology

theorem complex_log_norm_bound (w : ℂ) :
    ‖Complex.log w‖ ≤ |Real.log ‖w‖|+Real.pi := by
  unfold Complex.log
  calc
    _ ≤ ‖((Real.log ‖w‖):ℂ)‖+‖((Complex.arg w):ℂ)*Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖w‖|+|Complex.arg w| := by simp [norm_mul,Real.norm_eq_abs]
    _ ≤ _ := add_le_add_left (Complex.abs_arg_le_pi w) _

theorem actual_shifted_log_norm_bound (A : ℝ) (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ u : ℝ, 0 ≤ u →
      ‖Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)‖ ≤ L+Real.log (1+u) := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := actual_shifted_radial_comparable A hA
  let c0 := min c 1
  have hc0 : 0 < c0 := lt_min hc (by norm_num)
  have hlogC : 0 < Real.log (C+1) := Real.log_pos (by linarith)
  refine ⟨|Real.log c0|+Real.log (C+1)+Real.pi+1,by positivity,?_⟩
  intro σ hσ u hu
  let w := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1
  have hlow : c0 ≤ ‖w‖ := (min_le_left c 1).trans (by
    have hh := (hgeom σ hσ u hu).1
    nlinarith)
  have hw : 0 < ‖w‖ := hc0.trans_le hlow
  have hupper : ‖w‖ ≤ (C+1)*(1+u) := by
    have hh := (hgeom σ hσ u hu).2
    nlinarith
  have hu1 : 0 < 1+u := by linarith
  have habs : |Real.log ‖w‖| ≤ |Real.log c0|+Real.log (C+1)+Real.log (1+u) := by
    by_cases hbig : 1 ≤ ‖w‖
    · rw [abs_of_nonneg (Real.log_nonneg hbig)]
      have hh := Real.log_le_log hw hupper
      rw [Real.log_mul (by linarith : C+1≠0) hu1.ne'] at hh
      linarith [abs_nonneg (Real.log c0)]
    · have hsmall : ‖w‖ ≤ 1 := le_of_lt (lt_of_not_ge hbig)
      rw [abs_of_nonpos (Real.log_nonpos hw.le hsmall)]
      have hh := Real.log_le_log hc0 hlow
      have hlogu : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
      linarith [neg_le_abs (Real.log c0)]
  exact (complex_log_norm_bound w).trans (by linarith)

theorem actual_relative_log_norm_bound (A : ℝ) (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ a u : ℝ, 0 ≤ a → a ≤ u →
      ‖Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1)‖ ≤ 2*(L+Real.log (1+u)) := by
  obtain ⟨L,hL,hb⟩ := actual_shifted_log_norm_bound A hA
  refine ⟨L,hL,?_⟩
  intro σ hσ a u ha hau
  have hu : 0 ≤ u := ha.trans hau
  have hlog := Real.log_le_log (by linarith : 0 < 1+a) (by linarith : 1+a ≤ 1+u)
  exact (norm_sub_le _ _).trans (by linarith [hb σ hσ u hu,hb σ hσ a ha])

/-- The REAL part of the physical nonzero-frequency relative phase is
uniformly bounded even as the upper endpoint tends to infinity. The
sign s=-nu is essential; a bound by exp(norm phase) would lose this. -/
theorem actual_relative_phase_real_bound (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ ν a u : ℝ,
      0 ≤ ν → ν ≤ 1 → 0 ≤ a → a ≤ u →
      ((-2*(ν:ℂ))*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1))).re ≤ B := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := actual_shifted_radial_comparable A hA
  have hcC : c ≤ C := by
    simpa only [add_zero,mul_one] using ((hgeom 1 (Or.inl rfl) 0 (by norm_num)).1).trans
      ((hgeom 1 (Or.inl rfl) 0 (by norm_num)).2)
  have hratio : 1 ≤ C/c := (le_div_iff₀ hc).mpr (by simpa)
  have hlog : 0 ≤ Real.log (C/c) := Real.log_nonneg hratio
  refine ⟨2*Real.log (C/c),by positivity,?_⟩
  intro σ hσ ν a u hν hν1 ha hau
  let ya := ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1‖
  let yu := ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1‖
  have hu : 0 ≤ u := ha.trans hau
  have hya : 0 < ya := (mul_pos hc (by linarith)).trans_le (hgeom σ hσ a ha).1
  have hyu : 0 < yu := (mul_pos hc (by linarith)).trans_le (hgeom σ hσ u hu).1
  have hquot : ya/yu ≤ C/c := by
    apply (div_le_div_iff₀ hyu hc).mpr
    have hx := (hgeom σ hσ a ha).2
    have hy := (hgeom σ hσ u hu).1
    change ya ≤ C*(1+a) at hx
    change c*(1+u) ≤ yu at hy
    have hm := mul_le_mul_of_nonneg_left (show 1+a ≤ 1+u by linarith) (mul_pos hc hC).le
    nlinarith [mul_le_mul_of_nonneg_left hx hc.le,mul_le_mul_of_nonneg_left hy hC.le]
  have hd : Real.log ya-Real.log yu ≤ Real.log (C/c) := by
    rw [←Real.log_div hya.ne' hyu.ne']
    exact Real.log_le_log (div_pos hya hyu) hquot
  norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.log_re]
  change -(2*ν*(Real.log yu-Real.log ya)) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hd hν,mul_le_mul_of_nonneg_right hν1 hlog]

end RWZ.LowFrequencyBranchFirst.Far
