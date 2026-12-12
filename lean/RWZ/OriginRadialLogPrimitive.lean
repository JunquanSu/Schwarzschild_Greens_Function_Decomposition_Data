import RWZ.OriginRadialLogTail
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace RWZ.OriginRadialLog
open Set Filter Metric Complex FormalMultilinearSeries
open scoped Topology

private theorem local_series_disk {f : ℂ→ℂ} {a : ℕ→ℂ}
    (hp : HasFPowerSeriesAt f (ofScalars ℂ a) 0) :
    ∃R : ℝ,0<R ∧ Summable (fun n=>‖a n‖*R^n) ∧
      ∀z : ℂ,‖z‖<R→HasSum (fun n=>a n*z^n) (f z) := by
  have he := (hasFPowerSeriesAt_iff.mp hp).and (miracle_taylor_abs hp)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let R := ε/2
  have hR : 0<R := half_pos hε
  have hmem : (R:ℂ)∈ball 0 ε := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    dsimp [R]
    linarith
  have hr := hball hmem
  refine ⟨R,hR,?_,?_⟩
  · simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] using hr.2
  · intro z hz
    have heps : ‖z‖<ε := by dsimp [R] at hz;linarith
    have h := (hball (mem_ball_zero_iff.mpr heps)).1
    simpa only [coeff_ofScalars,smul_eq_mul,zero_add,mul_comm] using h

noncomputable def primitive (L : ℝ) (ν z : ℂ) : ℂ :=
  ∑'n : ℕ,miracleJet (regularizer L ν) (5+n)/((n+1:ℕ):ℂ)*z^(n+1)

private theorem primitive_term_hasDeriv (a z : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ=>a/((n+1:ℕ):ℂ)*z^(n+1)) (a*z^n) z := by
  have h := ((hasDerivAt_id z).pow (n+1)).const_mul (a/((n+1:ℕ):ℂ))
  apply h.congr_deriv
  simp only [Nat.add_sub_cancel,mul_one,id_eq]
  have hn : ((n+1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  rw [←mul_assoc,div_mul_cancel₀ _ hn]

theorem actual_primitive_exists_disk (L : ℝ) (ν : ℂ) :
    ∃R : ℝ,0<R ∧ ∀z : ℂ,‖z‖<R→
      HasDerivAt (primitive L ν) (tail L ν 5 z) z ∧ AnalyticAt ℂ (primitive L ν) z := by
  let a : ℕ→ℂ := fun n=>miracleJet (regularizer L ν) (5+n)
  obtain ⟨R,hR,ha,hf⟩ := local_series_disk (tail_hasFPower L ν 5)
  let F : ℕ→ℂ→ℂ := fun n z=>a n/((n+1:ℕ):ℂ)*z^(n+1)
  let u : ℕ→ℝ := fun n=>‖a n‖*R^(n+1)
  have hu : Summable u := by
    simpa only [u,pow_succ,mul_assoc,a] using ha.mul_right R
  have hdiff (n : ℕ) : DifferentiableOn ℂ (F n) (ball (0:ℂ) R) := by dsimp [F];fun_prop
  have hb (n : ℕ) (z : ℂ) (hz : z∈ball (0:ℂ) R) : ‖F n z‖≤u n := by
    have hzR : ‖z‖≤R := (mem_ball_zero_iff.mp hz).le
    have hn : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    dsimp [F,u]
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    exact mul_le_mul (div_le_self (norm_nonneg _) hn) (pow_le_pow_left₀ (norm_nonneg z) hzR (n+1))
      (by positivity) (norm_nonneg _)
  have hD := Complex.differentiableOn_tsum_of_summable_norm hu hdiff isOpen_ball hb
  have hA : AnalyticOnNhd ℂ (primitive L ν) (ball (0:ℂ) R) :=
    hD.analyticOnNhd isOpen_ball
  refine ⟨R,hR,fun z hz=>⟨?_,hA z (mem_ball_zero_iff.mpr hz)⟩⟩
  have hs := Complex.hasSum_deriv_of_summable_norm hu hdiff isOpen_ball hb (mem_ball_zero_iff.mpr hz)
  have he (n : ℕ) : deriv (F n) z=a n*z^n := (primitive_term_hasDeriv (a n) z n).deriv
  simp_rw [he] at hs
  have hder : deriv (primitive L ν) z=tail L ν 5 z := hs.unique (hf z hz)
  exact ((hD.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))).hasDerivAt).congr_deriv hder

theorem primitive_zero (L : ℝ) (ν : ℂ) : primitive L ν 0=0 := by
  simp [primitive]

end RWZ.OriginRadialLog
