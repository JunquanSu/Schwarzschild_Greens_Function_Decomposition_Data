import RWZ.PhysicalFrobeniusSumResidue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

namespace RWZ
open Complex Finset Filter PowerSeries Set Metric
open scoped Topology
set_option maxHeartbeats 800000

theorem physical_frobenius_coeff_analytic (w : ℕ → ℂ) (m : ℕ) (s : ℂ)
    (hs : ∀ j : ℕ, 0 < j → j ≤ m → (j:ℂ)+2*s ≠ 0) :
    AnalyticAt ℂ (fun t => physicalFrobeniusCoeff w t m) s := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [physical_frobenius_unit] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) s)
    | succ n =>
      simp only [physical_frobenius_step]
      apply AnalyticAt.div
      · apply AnalyticAt.add analyticAt_const
        apply Finset.analyticAt_sum
        intro l hl
        exact analyticAt_const.mul (ih l (mem_Ico.mp hl).2
          (fun j hj hjl => hs j hj (hjl.trans (mem_Ico.mp hl).2.le)))
      · fun_prop
      · exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) (hs (n+1) (by omega) le_rfl)

/-- Within radius 1/4 of one resonance there are no other resonances. -/
theorem physical_frobenius_local_clearance (N : ℕ) {s : ℂ}
    (hs : dist s (-(N:ℂ)/2) < 1/4) (hsN : s ≠ -(N:ℂ)/2) (m : ℕ) :
    (m:ℂ)+2*s ≠ 0 := by
  intro he
  have heq : s = -(m:ℂ)/2 := by linear_combination he/2
  have hmN : m ≠ N := by intro h; subst m; exact hsN heq
  rw [heq,dist_eq_norm] at hs
  have heval : -(m:ℂ)/2-(-(N:ℂ)/2) = (((N:ℝ)-(m:ℝ))/2:ℝ) := by push_cast; ring
  rw [heval,Complex.norm_real,Real.norm_eq_abs] at hs
  have hl := (abs_lt.mp hs).1
  have hu := (abs_lt.mp hs).2
  have hmle : m ≤ N := by
    have hh : (m:ℝ) < (N:ℝ)+1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)
  have hNle : N ≤ m := by
    have hh : (N:ℝ) < (m:ℝ)+1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)
  exact hmN (Nat.le_antisymm hmle hNle)

/-- Whole-series parameter meromorphy at each resonance, proved from
normal convergence and a removable singularity argument. -/
theorem physical_frobenius_sum_meromorphic (w : ℕ → ℂ) (N : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) {z : ℂ} (hz : R*‖z‖ < 1) :
    MeromorphicAt (fun s => physicalFrobeniusSum w s z) (-(N:ℂ)/2) := by
  let t : ℂ := -(N:ℂ)/2
  obtain ⟨P,hP,hb⟩ := physical_frobenius_regularized_uniform w N hw0 hN hC hR hw
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhdsWithin_iff.mp hb
  let U : Set ℂ := ball t (min δ (1/4))\{t}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUb (s : ℂ) (hs : s ∈ U) : ∀ m,
      ‖(s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
    apply hδb
    exact ⟨mem_ball.mpr (lt_of_lt_of_le hs.1 (min_le_left _ _)),hs.2⟩
  have hclear (s : ℂ) (hs : s ∈ U) (m : ℕ) : (m:ℂ)+2*s ≠ 0 :=
    physical_frobenius_local_clearance N (lt_of_lt_of_le hs.1 (min_le_right _ _)) hs.2 m
  have hg := (summable_geometric_of_lt_one (mul_nonneg hR.le (norm_nonneg z)) hz).mul_left P
  have hd : DifferentiableOn ℂ
      (fun s => ∑' m, ((s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m)*z^m) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm hg
    · intro m s hs
      exact (((analyticAt_id.add analyticAt_const).mul
        (physical_frobenius_coeff_analytic w m s (fun j _ _ => hclear s hs j))).mul
          analyticAt_const).differentiableAt.differentiableWithinAt
    · exact hU
    · intro m s hs
      rw [norm_mul,norm_pow]
      calc
        _ ≤ (P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right (hUb s hs m) (by positivity)
        _ = _ := by rw [mul_assoc,mul_pow]
  have heq : (fun s => ∑' m, ((s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m)*z^m) =
      (fun s => (s-t)*physicalFrobeniusSum w s z) := by
    ext s
    rw [physicalFrobeniusSum,←tsum_mul_left]
    congr 1
    ext m
    dsimp [t]
    ring
  rw [heq] at hd
  have hneigh : U ∈ 𝓝[≠] t := by
    simpa only [U,Set.diff_eq_compl_inter] using
      inter_mem_nhdsWithin ({t}ᶜ) (ball_mem_nhds t (lt_min hδ (by norm_num)))
  have hd2 : ∀ᶠ s in 𝓝[≠] t,
      DifferentiableAt ℂ (fun s => (s-t)^2*physicalFrobeniusSum w s z) s := by
    filter_upwards [hneigh] with s hs
    have h := (hd.differentiableAt (hU.mem_nhds hs)).mul (differentiableAt_id.sub_const t)
    convert h using 1
    ext s
    simp only [id_eq]
    ring
  have hr := physical_frobenius_sum_residue w N hw0 hN hC hR hw hz
  have hp : Tendsto (fun s : ℂ => s-t) (𝓝[≠] t) (𝓝 0) := by
    convert (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t using 1
    simp
  have hc : ContinuousAt (fun s => (s-t)^2*physicalFrobeniusSum w s z) t := by
    rw [ContinuousAt,←nhdsNE_sup_pure,tendsto_sup]
    refine ⟨?_,tendsto_pure_nhds _ _⟩
    have ht := hp.mul hr
    convert ht using 1
    · ext s
      dsimp [t]
      ring
    · simp
  refine ⟨2,?_⟩
  simpa only [smul_eq_mul] using
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd2 hc

end RWZ
