import RWZ.RegularizedIncidenceQuadrantGlobal

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric Complex Real
open scoped Topology

theorem model_closed_quadrant_bound {k : ℂ} (hk : 0 ≤ k.re) : ‖incidenceModel k‖ ≤ 4 := by
  have he : ‖Complex.exp (-(4*Real.pi:ℂ)*k)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hr : (-(4*Real.pi:ℂ)*k).re= -4*Real.pi*k.re := by simp [Complex.mul_re]
    rw [hr]
    exact mul_nonpos_of_nonpos_of_nonneg (by have := Real.pi_pos; linarith) hk
  unfold incidenceModel
  calc
    _ ≤ ‖(1:ℂ)‖+‖3*Complex.exp (-(4*Real.pi:ℂ)*k)‖ := norm_add_le _ _
    _ = 1+3*‖Complex.exp (-(4*Real.pi:ℂ)*k)‖ := by rw [norm_one,norm_mul]; norm_num
    _ ≤ 4 := by linarith

theorem error_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {k : ℂ} (hk : 0 < k.re) : AnalyticAt ℂ (error p ell hell) k :=
  (value_analytic p ell hell hk).sub (by unfold incidenceModel; fun_prop)

theorem error_continuous_closed_exterior (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ContinuousOn (error p ell hell) (closedExterior p ell) :=
  (value_continuous_closed_exterior p ell hell).sub
    (by unfold incidenceModel; fun_prop : Continuous incidenceModel).continuousOn

theorem error_diffContOnCl (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {r R : ℝ} (hr : originRadius p ell ≤ r) :
    DiffContOnCl ℂ (error p ell hell) (fourthQuadrantAnnulus r R) :=
  (actual_diffContOnCl p ell hell hr).sub
    (by unfold incidenceModel; fun_prop : Differentiable ℂ incidenceModel).diffContOnCl

/-- Bounded ACTUAL model error, ready for MAIN's harmonic comparison.
The bound is a theorem output; the NIA input was independently derived
from the frozen local physical critical matching packet. -/
theorem actual_RW_global_error_bound (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 M : ℝ, 1 ≤ R0 ∧ 0 < M ∧ ∀ k : ℂ,
      0 ≤ k.re → k.im ≤ 0 → R0 ≤ ‖k‖ → ‖error .axial ell hell k‖ ≤ M := by
  obtain ⟨R0,M,hR,hM,hb⟩ := actual_RW_global_bound ell hell
  refine ⟨R0,M+4,hR,by positivity,?_⟩
  intro k hre him hn
  exact (norm_sub_le _ _).trans (add_le_add (hb k hre him hn) (model_closed_quadrant_bound hre))

/-- Complete actual RW input for MAIN's harmonic maximum comparison:
one cutoff, a global error bound, the native annular regularity contract
and both actual axis rates, with no requested conclusion as a premise. -/
theorem actual_RW_backend (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 M CR CN : ℝ, 1 ≤ R0 ∧ originRadius .axial ell ≤ R0 ∧
      0 < M ∧ 0 < CR ∧ 0 < CN ∧
      (∀ k : ℂ, 0 ≤ k.re → k.im ≤ 0 → R0 ≤ ‖k‖ → ‖error .axial ell hell k‖ ≤ M) ∧
      (∀ r R : ℝ, R0 ≤ r → DiffContOnCl ℂ (error .axial ell hell) (fourthQuadrantAnnulus r R)) ∧
      (∀ R : ℝ, R0 ≤ R → ‖error .axial ell hell (R:ℂ)‖ ≤ CR/R ∧
        ‖error .axial ell hell (-I*(R:ℂ))‖ ≤ CN/sqrt R) := by
  obtain ⟨RG,M,hRG,hM,hb⟩ := actual_RW_global_error_bound ell hell
  obtain ⟨CR,hCR,hbR⟩ := actual_positive_real_model_rate .axial ell hell
  obtain ⟨RN,CN,hRN,hCN,hbN⟩ := actual_NIA_model_rate ell hell
  let R0 := max RG (max RN (originRadius .axial ell))
  have hG : RG ≤ R0 := le_max_left _ _
  have hN : RN ≤ R0 := (le_max_left _ _).trans (le_max_right _ _)
  have hO : originRadius .axial ell ≤ R0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R0,M,CR,CN,hRG.trans hG,hO,hM,hCR,hCN,?_,?_,?_⟩
  · intro k hre him hn
    exact hb k hre him (hG.trans hn)
  · intro r R hr
    exact error_diffContOnCl .axial ell hell (hO.trans hr)
  · intro R hR
    exact ⟨hbR R (hRG.trans (hG.trans hR)),hbN R (hN.trans hR)⟩

end RWZ.RegularizedIncidenceQuadrant
