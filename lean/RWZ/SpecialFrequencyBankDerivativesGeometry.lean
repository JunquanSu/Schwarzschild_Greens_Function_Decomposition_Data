import RWZ.ExteriorCollarFamily
import RWZ.SpecialFrequencyFullKernel

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def bankDerivativeHeight : ℝ := ExteriorCollar.farHeight+1
noncomputable def bankDerivativeTilt : ℝ := -1/8

theorem bank_derivative_height : ExteriorCollar.farHeight < bankDerivativeHeight := by
  dsimp [bankDerivativeHeight]; linarith

theorem bank_derivative_height_positive : 0 < bankDerivativeHeight := by
  have h := ExteriorCollar.far_height_large
  dsimp [bankDerivativeHeight]; linarith

theorem bank_derivative_admissible {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    ExteriorCollar.RayAdmissible 1 bankDerivativeHeight bankDerivativeTilt σ :=
  ⟨by norm_num,bank_derivative_height.le,by norm_num [bankDerivativeTilt,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)],hσ⟩

/-- Actual AS damping is positive on the tilted ray, not zero as it is on
its vertical boundary counterpart. No high-frequency cutoff is used. -/
theorem bank_derivative_AS_damping (σ : ℝ) :
    (ExteriorCollar.damping (-4) bankDerivativeTilt σ).re = 1/2 := by
  norm_num [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re]

theorem bank_derivative_disk_damping {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ}
    (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) :
    1/4 ≤ (ExteriorCollar.damping s bankDerivativeTilt σ).re := by
  have hn : ‖s+4‖ ≤ (1/8:ℝ) := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hr := (Complex.abs_re_le_norm (s+4)).trans hn
  have hi := (Complex.abs_im_le_norm (s+4)).trans hn
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at hr hi
  norm_num at hr hi
  rcases hσ with rfl|rfl <;>
    norm_num [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re,Complex.mul_im] <;>
    linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hi).1,(abs_le.mp hi).2]

theorem bank_derivative_disk_subset {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    closedBall (-4:ℂ) (1/8:ℝ) ⊆ ExteriorCollar.dampingDomain bankDerivativeTilt σ := by
  intro s hs
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (bank_derivative_disk_damping hσ hs)

noncomputable def bankDerivativeDescent (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) : RadialState :=
  ExteriorCollar.descentState p ell 1 bankDerivativeHeight bankDerivativeTilt σ s bankDerivativeHeight

noncomputable def bankDerivativeSeed (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) : RadialState :=
  ((bankDerivativeDescent p ell σ s).1,(-s)*(bankDerivativeDescent p ell σ s).2)

theorem bank_derivative_descent_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (bankDerivativeDescent p ell σ)
      (ExteriorCollar.dampingDomain bankDerivativeTilt σ) :=
  ExteriorCollar.descent_parameter_holomorphic p ell hell (by norm_num)
    (bank_derivative_admissible hσ) bankDerivativeHeight

theorem bank_derivative_seed_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (bankDerivativeSeed p ell σ)
      (ExteriorCollar.dampingDomain bankDerivativeTilt σ) := by
  intro s hs
  have hh := bank_derivative_descent_analytic p ell hell hσ s hs
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hh
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hh
  exact h0.prod (analyticAt_id.neg.mul h1)

/-- Both analytic rows on a WHOLE fixed local disk around -4. -/
theorem bank_derivative_seed_disk (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (bankDerivativeSeed p ell σ) (closedBall (-4:ℂ) (1/8:ℝ)) :=
  (bank_derivative_seed_analytic p ell hell hσ).mono (bank_derivative_disk_subset hσ)

end RWZ
#print axioms RWZ.bank_derivative_seed_disk
