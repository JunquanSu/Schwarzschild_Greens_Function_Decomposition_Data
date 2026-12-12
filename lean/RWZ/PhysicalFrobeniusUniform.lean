import RWZ.PhysicalFrobeniusConvergence
import Mathlib.Analysis.Normed.Group.Tannery

namespace RWZ
open Complex Finset Filter PowerSeries
open scoped Topology
set_option maxHeartbeats 800000

/-- The same elementary tail estimate applies to regularized coefficients.
Only a finite prefix and the exact recurrence are inputs. -/
theorem physical_frobenius_uniform_tail (w g : ℕ → ℂ) (s : ℂ) (M : ℕ)
    {C R P S : ℝ} (hC : 0 < C) (hR : 0 < R) (hP : 0 ≤ P)
    (hs : ‖s‖ ≤ S) (hM : 2*S+C+1 < (M:ℝ))
    (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hg : ∀ m, m < M → ‖g m‖ ≤ P*R^m)
    (hr : ∀ m, 0 < m → g m =
      (∑ l ∈ range m, w (m-l)*g l)/((m:ℂ)*((m:ℂ)+2*s))) :
    ∀ m, ‖g m‖ ≤ P*R^m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hmM : m < M
    · exact hg m hmM
    · have hMp : 0 < M := by
        by_contra hn
        rw [Nat.eq_zero_of_not_pos hn] at hM
        norm_num at hM
        linarith [norm_nonneg s]
      have hm0 : 0 < m := by omega
      have hml : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast (not_lt.mp hmM)
      have hrev : (m:ℝ)-2*‖s‖ ≤ ‖(m:ℂ)+2*s‖ := by
        simpa [norm_mul] using norm_sub_norm_le (m:ℂ) (-(2:ℂ)*s)
      have hfac : C ≤ ‖(m:ℂ)+2*s‖ := by linarith
      have hden : (m:ℝ)*C ≤ ‖(m:ℂ)*((m:ℂ)+2*s)‖ := by
        rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg m)
      have hdp : 0 < ‖(m:ℂ)*((m:ℂ)+2*s)‖ :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hm0) hC) hden
      rw [hr m hm0,norm_div]
      apply (div_le_iff₀ hdp).mpr
      calc
        _ ≤ ∑ l ∈ range m, ‖w (m-l)*g l‖ := norm_sum_le _ _
        _ ≤ ∑ _l ∈ range m, C*P*R^m := by
          apply sum_le_sum
          intro l hl
          rw [norm_mul]
          calc
            _ ≤ (C*R^(m-l))*(P*R^l) := mul_le_mul (hw (m-l)) (ih l (mem_range.mp hl)) (norm_nonneg _) (by positivity)
            _ = _ := by rw [mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel (mem_range.mp hl).le]
        _ = (P*R^m)*((m:ℝ)*C) := by simp [mul_comm]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (mul_nonneg hP (pow_pos hR _).le)

theorem physical_frobenius_regularized_recurrence (w : ℕ → ℂ) (s t : ℂ) {m : ℕ}
    (hm : 0 < m) :
    (s-t)*physicalFrobeniusCoeff w s m =
      (∑ l ∈ range m, w (m-l)*((s-t)*physicalFrobeniusCoeff w s l)) /
        ((m:ℂ)*((m:ℂ)+2*s)) := by
  have hnum : w m+∑ l ∈ Ico 1 m, w (m-l)*physicalFrobeniusCoeff w s l =
      ∑ l ∈ range m, w (m-l)*physicalFrobeniusCoeff w s l := by
    rw [←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
    simp [physical_frobenius_unit]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [physical_frobenius_step,hnum,←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro l hl
  ring

/-- A common geometric majorant near a resonance, after multiplying by its
linear pole factor. Obtained from finite coefficient limits plus the ODE
recurrence; no infinite-sum bound is assumed. -/
theorem physical_frobenius_regularized_uniform (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s in 𝓝[≠] (-(N:ℂ)/2), ∀ m,
      ‖(s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
  let t : ℂ := -(N:ℂ)/2
  let S : ℝ := ‖t‖+1
  obtain ⟨M,hM⟩ := exists_nat_gt (2*S+C+1)
  let a := fun m => coeff ℂ m (physicalReflectedResidueSeries w N)
  let P := 1+∑ l ∈ range M, (‖a l‖+1)/R^l
  have hP : 1 ≤ P := by
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun l _ => div_nonneg (by positivity) (pow_pos hR l).le)
  have hfinite : ∀ᶠ s in 𝓝[≠] t, ∀ l ∈ range M,
      ‖(s+(N:ℂ)/2)*physicalFrobeniusCoeff w s l‖ ≤ P*R^l := by
    rw [eventually_all_finset]
    intro l hl
    have ht := (physical_frobenius_all_residue_limits w N hw0 hN l).norm
    have hb := ht.eventually (eventually_lt_nhds (lt_add_one ‖a l‖))
    filter_upwards [hb] with s hs
    have hp := single_le_sum (fun l (_ : l ∈ range M) =>
      div_nonneg (show 0 ≤ ‖a l‖+1 by positivity) (pow_pos hR l).le) hl
    have he : ‖a l‖+1 ≤ P*R^l := by
      apply (div_le_iff₀ (pow_pos hR l)).mp
      dsimp [P]
      linarith
    exact hs.le.trans he
  have hS : ∀ᶠ s in 𝓝[≠] t, ‖s‖ ≤ S := by
    have ht : Tendsto (fun s : ℂ => ‖s‖) (𝓝[≠] t) (𝓝 ‖t‖) :=
      continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (ht.eventually (eventually_lt_nhds (lt_add_one ‖t‖))).mono (fun _ h => h.le)
  refine ⟨P,lt_of_lt_of_le zero_lt_one hP,?_⟩
  filter_upwards [hfinite,hS] with s hprefix hs
  apply physical_frobenius_uniform_tail w _ s M hC hR (le_trans zero_le_one hP) hs hM hw
  · intro l hl
    exact hprefix l (mem_range.mpr hl)
  · intro m hm
    simpa [t,sub_eq_add_neg,neg_div] using physical_frobenius_regularized_recurrence w s t hm

/-- The infinite series and parameter-residue limit now commute on an actual
nonzero disk, with the majorant proved above. -/
theorem physical_frobenius_sum_residue_limit (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) {z : ℂ} (hz : R*‖z‖ < 1) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusSum w s z)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (∑' m, coeff ℂ m (physicalReflectedResidueSeries w N)*z^m)) := by
  obtain ⟨P,hP,hb⟩ := physical_frobenius_regularized_uniform w N hw0 hN hC hR hw
  have hg := (summable_geometric_of_lt_one (mul_nonneg hR.le (norm_nonneg z)) hz).mul_left P
  have ht := tendsto_tsum_of_dominated_convergence hg
    (fun m => (physical_frobenius_all_residue_limits w N hw0 hN m).mul_const (z^m))
    (hb.mono (fun s hs m => by
      rw [norm_mul,norm_pow]
      calc
        _ ≤ (P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right (hs m) (by positivity)
        _ = _ := by rw [mul_assoc,mul_pow]))
  convert ht using 1
  ext s
  rw [physicalFrobeniusSum,←tsum_mul_left]
  congr 1
  ext m
  ring

end RWZ
