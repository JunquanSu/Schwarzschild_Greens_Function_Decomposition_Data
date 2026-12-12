import RWZ.ExteriorJostSpacePotential

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Metric
open scoped Topology

theorem base_disk_control (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall w (2*r) ⊆ exteriorRightHalfPlane)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ D M : ℝ, 0 < D ∧ 0 < M ∧ Integrable (fun u : ℝ => D/(1+u^2)) ∧
      ∀ X ∈ closedBall w (2*r), Integrable (basePotential p ell X σ) ∧
        mass (basePotential p ell X σ) ≤ M ∧
        ∀ u : ℝ, ‖basePotential p ell X σ u‖ ≤ D/(1+u^2) := by
  obtain ⟨D,hD,hb⟩ := base_potential_disk_majorant p ell hell hr hball hσ
  have hi : Integrable (fun u : ℝ => D/(1+u^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul D
  refine ⟨D,D*Real.pi,hD,mul_pos hD Real.pi_pos,hi,?_⟩
  intro X hX
  have hXre : 0 < X.re := hball hX
  have hW : Integrable (basePotential p ell X σ) :=
    hi.mono' (base_potential_continuous p ell hell hXre σ).aestronglyMeasurable
      (Eventually.of_forall (hb X hX))
  refine ⟨hW,?_,hb X hX⟩
  calc
    _ ≤ ∫ u : ℝ, D/(1+u^2) := integral_mono hW.norm hi (hb X hX)
    _ = D*Real.pi := by
      simp only [div_eq_mul_inv]
      rw [integral_const_mul,integral_univ_inv_one_add_sq]

theorem base_potential_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X : ℂ} (hX : 0 < X.re) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Integrable (basePotential p ell X σ) := by
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball exterior_right_halfplane_open hX
  obtain ⟨D,M,hD,hM,hi,hb⟩ := base_disk_control p ell hell hr hball hσ
  exact (hb X (mem_closedBall_self (by positivity))).1

end RWZ.ExteriorJost
