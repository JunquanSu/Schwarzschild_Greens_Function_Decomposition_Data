import RWZ.LowFrequencyBranchFirstFarTail

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory ExteriorJost
open scoped Topology

noncomputable def matchedMajorant (C0 C1 L R : ℝ) : ℝ :=
  R^3*(C0*(L+Real.log (1+R^2)+1)/(1+R^2)^2+
    C1*(1/R^3)*(L+Real.log (1+R^2)+1)/(1+R^2))

theorem matched_majorant_tendsto {C0 C1 L : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hL : 0 ≤ L) :
    Tendsto (matchedMajorant C0 C1 L) atTop (𝓝 0) := by
  have hlog : Tendsto (fun R : ℝ => Real.log (1+R)/R) atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
    apply hh.congr'
    exact Eventually.of_forall (fun R => by
      simp only [Function.comp_apply,id_eq,pow_one,one_mul]
      rw [show 1+R+(-1)=R by ring])
  have hconst : Tendsto (fun R : ℝ => (L+1)/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (L+1)
  have hlim : Tendsto (fun R : ℝ => (C0+C1)*((L+1+2*Real.log (1+R))/R)) atTop (𝓝 0) := by
    convert ((hconst.add (hlog.const_mul 2)).const_mul (C0+C1)) using 1
    · funext R
      ring
    · ring
  have hb : ∀ᶠ R : ℝ in atTop, 0 ≤ matchedMajorant C0 C1 L R ∧
      matchedMajorant C0 C1 L R ≤ (C0+C1)*((L+1+2*Real.log (1+R))/R) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hden : 0 < 1+R^2 := by positivity
    have hY : 0 ≤ L+Real.log (1+R^2)+1 := by
      have hh : 0 ≤ Real.log (1+R^2) := Real.log_nonneg (by nlinarith [sq_nonneg R])
      positivity
    have hlog2 : Real.log (1+R^2) ≤ 2*Real.log (1+R) := by
      have hh := Real.log_le_log hden (show 1+R^2 ≤ (1+R)^2 by nlinarith)
      rw [Real.log_pow] at hh
      exact hh
    have h3 : R^3/(1+R^2)^2 ≤ 1/R := by
      apply (div_le_div_iff₀ (pow_pos hden _) hR0).mpr
      nlinarith [sq_nonneg (R^2)]
    have h2 : 1/(1+R^2) ≤ 1/R :=
      one_div_le_one_div_of_le hR0 (by nlinarith [sq_nonneg (R-1)])
    have he : matchedMajorant C0 C1 L R = C0*(L+Real.log (1+R^2)+1)*(R^3/(1+R^2)^2)+
        C1*(L+Real.log (1+R^2)+1)*(1/(1+R^2)) := by
      unfold matchedMajorant
      field_simp [hR0.ne',hden.ne']
      ring
    rw [he]
    constructor
    · positivity
    · calc
        _ ≤ C0*(L+Real.log (1+R^2)+1)*(1/R)+C1*(L+Real.log (1+R^2)+1)*(1/R) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 (mul_nonneg hC0 hY))
            (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC1 hY))
        _ ≤ C0*(L+1+2*Real.log (1+R))*(1/R)+C1*(L+1+2*Real.log (1+R))*(1/R) :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hC0) (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC1) (by positivity))
        _ = _ := by ring
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) hlim

theorem cubic_frequency_tendsto : Tendsto (fun R : ℝ => 1/R^3) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3≠0))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    change 0 < 1/R^3
    positivity

/-- A proved o(nu) ACTUAL far-kernel comparison error on the fixed
matching scale nu=R^-3, T=R². The canonical Jost ratio in the integrand
is unchanged. No fitted/matching or target-error premise is supplied. -/
theorem actual_matched_far_error_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖∫ u : ℝ in Ioi (R^2),
      actualErrorIntegrand ell (1/R^3) A σ t u‖) atTop (𝓝 0) := by
  obtain ⟨C0,C1,L,hC0,hC1,hL,he⟩ := actual_infinite_tail_error ell hell hA hσ
  have hlim := matched_majorant_tendsto hC0.le hC1.le hL.le
  have hb : ∀ᶠ R : ℝ in atTop, 0 ≤ R^3*‖∫ u : ℝ in Ioi (R^2),actualErrorIntegrand ell (1/R^3) A σ t u‖ ∧
      R^3*‖∫ u : ℝ in Ioi (R^2),actualErrorIntegrand ell (1/R^3) A σ t u‖ ≤ matchedMajorant C0 C1 L R := by
    filter_upwards [eventually_ge_atTop (1:ℝ),cubic_frequency_tendsto.eventually he,
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR hdata htR
    constructor
    · positivity
    · exact mul_le_mul_of_nonneg_left (hdata t (R^2) ht htR).2 (by positivity)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) hlim

end RWZ.LowFrequencyBranchFirst.Far
