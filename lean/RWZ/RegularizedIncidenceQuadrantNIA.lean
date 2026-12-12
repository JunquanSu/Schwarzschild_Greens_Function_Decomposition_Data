import RWZ.RegularizedIncidenceQuadrantAxis
import RWZ.PhysicalIncidenceN1

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric Complex Real PhysicalIncidenceProjector
open scoped Topology

theorem multiplier_model_dictionary (s : ℂ) :
    1+3*(PhysicalIncidenceN1.mu s)⁻¹^2=incidenceModel (I*s) := by
  have he : (PhysicalIncidenceN1.mu s)⁻¹^2=Complex.exp (-(4*Real.pi:ℂ)*(I*s)) := by
    rw [inv_pow,PhysicalIncidenceN1.mu,multiplier_square,←Complex.exp_neg]
    congr 1
    ring
  rw [he]
  rfl

/-- Actual all-real high-NIA estimate, lattice included, obtained from
Locke's independent frozen local critical matching theorem. -/
theorem actual_NIA_model_rate (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 C : ℝ, 1 ≤ R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R →
      ‖error .axial ell hell (-I*(R:ℂ))‖ ≤ C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := PhysicalIncidenceN1.actual_plus_error ell hell
    (by norm_num : (0:ℝ)<1)
  refine ⟨max 1 (max R0 (threshold .axial ell 1)),C,le_max_left _ _,hC,?_⟩
  intro R hR
  have hr0 : R0 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hrj : threshold .axial ell 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have he := hb R hr0 (-(R:ℂ)) (by simp)
  rw [multiplier_model_dictionary] at he
  unfold error
  rw [value_NIA_eq_hatA .axial ell hell hrj]
  simpa only [mul_neg,neg_mul] using he

theorem model_NIA_bound (R : ℝ) : ‖incidenceModel (-I*(R:ℂ))‖ ≤ 4 := by
  unfold incidenceModel
  have he : ‖Complex.exp (-(4*Real.pi:ℂ)*(-I*(R:ℂ)))‖=1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  exact (norm_add_le (1:ℂ) _).trans_eq (by rw [norm_one,norm_mul,he]; norm_num)

/-- A genuine actual boundary bound, no NIA error premise. -/
theorem actual_NIA_bound (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ R : ℝ, R0 ≤ R → ‖value .axial ell hell (-I*(R:ℂ))‖ ≤ 5 := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_NIA_model_rate ell hell
  refine ⟨max R0 (C^2),hR0.trans (le_max_left _ _),?_⟩
  intro R hR
  have hr : R0 ≤ R := (le_max_left _ _).trans hR
  have hp : 0 < R := lt_of_lt_of_le (by linarith : 0 < R0) hr
  have hs : 0 < sqrt R := sqrt_pos.mpr hp
  have hCs : C ≤ sqrt R := by nlinarith [sq_sqrt hp.le,(le_max_right R0 (C^2)).trans hR]
  have he := (hb R hr).trans ((div_le_one hs).mpr hCs)
  calc
    _ = ‖error .axial ell hell (-I*(R:ℂ))+incidenceModel (-I*(R:ℂ))‖ := by unfold error; rw [sub_add_cancel]
    _ ≤ ‖error .axial ell hell (-I*(R:ℂ))‖+‖incidenceModel (-I*(R:ℂ))‖ := norm_add_le _ _
    _ ≤ 5 := by linarith [model_NIA_bound R]

end RWZ.RegularizedIncidenceQuadrant
