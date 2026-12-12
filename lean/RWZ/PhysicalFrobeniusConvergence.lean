import RWZ.PhysicalFrobeniusAllResidues

namespace RWZ
open Complex Finset Filter
open scoped Topology NNReal ENNReal
set_option maxHeartbeats 800000

/-- Holomorphic physical input has an exponential coefficient majorant.
This follows from its actual Taylor expansion, not from a proposed bound. -/
theorem physical_taylor_exponential_bound (W : ℂ → ℂ) (hW : AnalyticAt ℂ W 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j, ‖physicalTaylorCoeff W j‖ ≤ C*R^j := by
  have hp := hW.hasFPowerSeriesAt
  obtain ⟨C,R,hC,hR,hb⟩ :=
    (FormalMultilinearSeries.ofScalars ℂ (fun j => iteratedDeriv j W 0/(j.factorial:ℂ))).le_mul_pow_of_radius_pos hp.radius_pos
  refine ⟨C,R,hC,hR,?_⟩
  intro j
  simpa [FormalMultilinearSeries.ofScalars_norm,physicalTaylorCoeff,div_eq_mul_inv,mul_comm] using hb j

private theorem numerator_range (w : ℕ → ℂ) (s : ℂ) {m : ℕ} (hm : 0 < m) :
    w m+∑ l ∈ Ico 1 m, w (m-l)*physicalFrobeniusCoeff w s l =
      ∑ l ∈ range m, w (m-l)*physicalFrobeniusCoeff w s l := by
  rw [←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
  simp [physical_frobenius_unit]

/-- Exponential growth of every recursively constructed coefficient at each
fixed parameter, including the field's assigned values at resonances. -/
theorem physical_frobenius_exponential_bound (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j) :
    ∃ P : ℝ, 0 < P ∧ ∀ m, ‖physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*‖s‖+C+1)
  let P := 1+∑ l ∈ range M, ‖physicalFrobeniusCoeff w s l‖/R^l
  have hP : 1 ≤ P := by
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun l _ => div_nonneg (norm_nonneg _) (pow_pos hR l).le)
  refine ⟨P,lt_of_lt_of_le zero_lt_one hP,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hmM : m < M
    · have hb := single_le_sum (fun l (_ : l ∈ range M) =>
          div_nonneg (norm_nonneg (physicalFrobeniusCoeff w s l)) (pow_pos hR l).le)
          (mem_range.mpr hmM)
      apply (div_le_iff₀ (pow_pos hR m)).mp
      dsimp [P]
      linarith
    · have hm0 : 0 < m := by
        have hMp : 0 < M := by
          by_contra hn
          have : M = 0 := Nat.eq_zero_of_not_pos hn
          rw [this] at hM
          norm_num at hM
          linarith [norm_nonneg s]
        omega
      have hml : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast (not_lt.mp hmM)
      have hrev : (m:ℝ)-2*‖s‖ ≤ ‖(m:ℂ)+2*s‖ := by
        simpa [norm_mul] using norm_sub_norm_le (m:ℂ) (-(2:ℂ)*s)
      have hfac : C ≤ ‖(m:ℂ)+2*s‖ := by linarith
      have hden : (m:ℝ)*C ≤ ‖(m:ℂ)*((m:ℂ)+2*s)‖ := by
        rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg m)
      have hdenpos : 0 < ‖(m:ℂ)*((m:ℂ)+2*s)‖ :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hm0) hC) hden
      have hnum : ‖∑ l ∈ range m, w (m-l)*physicalFrobeniusCoeff w s l‖ ≤
          (m:ℝ)*(C*P*R^m) := by
        calc
          _ ≤ ∑ l ∈ range m, ‖w (m-l)*physicalFrobeniusCoeff w s l‖ := norm_sum_le _ _
          _ ≤ ∑ _l ∈ range m, C*P*R^m := by
            apply sum_le_sum
            intro l hl
            rw [norm_mul]
            calc
              _ ≤ (C*R^(m-l))*(P*R^l) := mul_le_mul (hw (m-l)) (ih l (mem_range.mp hl)) (norm_nonneg _) (by positivity)
              _ = _ := by rw [mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel (mem_range.mp hl).le]
          _ = _ := by simp [mul_comm]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
      rw [physical_frobenius_step,numerator_range w s (by omega),norm_div]
      apply (div_le_iff₀ hdenpos).mpr
      calc
        _ ≤ ((n+1:ℕ):ℝ)*(C*P*R^(n+1)) := hnum
        _ = (P*R^(n+1))*(((n+1:ℕ):ℝ)*C) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden
          (mul_nonneg (le_trans zero_le_one hP) (pow_pos hR _).le)

theorem physical_frobenius_local_summable (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    Summable (fun m => ‖physicalFrobeniusCoeff w s m*z^m‖) := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound w s hC hR hw
  have hg := (summable_geometric_of_lt_one (mul_nonneg hR.le (norm_nonneg z)) hz).mul_left P
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
  intro m
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right (hb m) (by positivity)
    _ = _ := by rw [mul_assoc,mul_pow]

/-- Actual physical input has a nonzero disk of absolute Frobenius convergence.
No asymptotic, residue or recurrence premise is supplied by the caller. -/
theorem physical_rw_frobenius_converges (L : ℝ) (s : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      Summable (fun m => ‖physicalFrobeniusCoeff (physicalRWCoeff L) s m*z^m‖) := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  refine ⟨R⁻¹,inv_pos.mpr hR,?_⟩
  intro z hz
  apply physical_frobenius_local_summable _ s hC hR hb
  calc
    R*‖z‖ < R*R⁻¹ := mul_lt_mul_of_pos_left hz hR
    _ = 1 := mul_inv_cancel₀ hR.ne'

theorem physical_zerilli_frobenius_converges {lam : ℝ} (hlam : 0 < lam) (s : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      Summable (fun m => ‖physicalFrobeniusCoeff (physicalZerilliCoeff lam) s m*z^m‖) := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam 0 (by simp))
  refine ⟨R⁻¹,inv_pos.mpr hR,?_⟩
  intro z hz
  apply physical_frobenius_local_summable _ s hC hR hb
  calc
    R*‖z‖ < R*R⁻¹ := mul_lt_mul_of_pos_left hz hR
    _ = 1 := mul_inv_cancel₀ hR.ne'

noncomputable def physicalFrobeniusSum (w : ℕ → ℂ) (s z : ℂ) : ℂ :=
  ∑' m, physicalFrobeniusCoeff w s m*z^m

theorem physical_frobenius_has_power_series (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j) :
    HasFPowerSeriesAt (physicalFrobeniusSum w s)
      (FormalMultilinearSeries.ofScalars ℂ (physicalFrobeniusCoeff w s)) 0 := by
  let q : ℝ≥0 := ⟨(2*R)⁻¹, inv_nonneg.mpr (by positivity)⟩
  have hq : 0 < (q:ℝ) := inv_pos.mpr (mul_pos (by norm_num) hR)
  have hRq : R*(q:ℝ) < 1 := by
    change R*(2*R)⁻¹ < 1
    have he : R*(2*R)⁻¹ = 1/2 := by field_simp; ring
    rw [he]
    norm_num
  have hz : R*‖((q:ℝ):ℂ)‖ < 1 := by simpa [abs_of_pos hq] using hRq
  have hs := physical_frobenius_local_summable w s hC hR hw hz
  let p := FormalMultilinearSeries.ofScalars ℂ (physicalFrobeniusCoeff w s)
  have hr : (q:ENNReal) ≤ p.radius := p.le_radius_of_summable_norm (by
    simpa [p,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,abs_of_pos hq] using hs)
  have hp : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hq) hr
  have heq : physicalFrobeniusSum w s = p.sum := by
    ext z
    change (∑' m, physicalFrobeniusCoeff w s m*z^m) =
      FormalMultilinearSeries.ofScalarsSum (physicalFrobeniusCoeff w s) z
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul]
  rw [heq]
  exact (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt

theorem physical_rw_frobenius_analytic (L : ℝ) (s : ℂ) :
    AnalyticAt ℂ (physicalFrobeniusSum (physicalRWCoeff L) s) 0 := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  exact (physical_frobenius_has_power_series _ s hC hR hb).analyticAt

theorem physical_zerilli_frobenius_analytic {lam : ℝ} (hlam : 0 < lam) (s : ℂ) :
    AnalyticAt ℂ (physicalFrobeniusSum (physicalZerilliCoeff lam) s) 0 := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam 0 (by simp))
  exact (physical_frobenius_has_power_series _ s hC hR hb).analyticAt

end RWZ
