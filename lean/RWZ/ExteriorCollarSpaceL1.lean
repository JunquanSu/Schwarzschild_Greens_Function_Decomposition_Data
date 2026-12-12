import RWZ.ExteriorCollarSpacePotential

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Metric
open scoped Topology

theorem spatial_disk_control (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {w : ℂ} {r eta sig : ℝ} (hr : 0 < r)
    (hball : closedBall w (2*r) ⊆ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    ∃ D M : ℝ, 0 < D ∧ 0 < M ∧ Integrable (fun u : ℝ => D/(1+u^2)) ∧
      ∀ X ∈ closedBall w (2*r), Integrable (spatialPotential p ell X eta sig) ∧
        ExteriorJost.mass (spatialPotential p ell X eta sig) ≤ M ∧
        ∀ u : ℝ, ‖spatialPotential p ell X eta sig u‖ ≤ D/(1+u^2) := by
  obtain ⟨D,hD,hb⟩ := spatial_potential_disk_majorant p ell hell hr hball heta hsig
  have hi : Integrable (fun u : ℝ => D/(1+u^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul D
  refine ⟨D,D*Real.pi,hD,mul_pos hD Real.pi_pos,hi,?_⟩
  intro X hX
  have hW : Integrable (spatialPotential p ell X eta sig) :=
    hi.mono' (spatial_potential_continuous p ell hell (hball hX) heta hsig).aestronglyMeasurable
      (Eventually.of_forall (hb X hX))
  refine ⟨hW,?_,hb X hX⟩
  calc
    _ ≤ ∫ u : ℝ, D/(1+u^2) := integral_mono hW.norm hi (hb X hX)
    _ = D*Real.pi := by
      simp only [div_eq_mul_inv]
      rw [integral_const_mul,integral_univ_inv_one_add_sq]

theorem spatial_potential_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X : ℂ} {eta sig : ℝ} (hX : X ∈ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    Integrable (spatialPotential p ell X eta sig) := by
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball (spatial_domain_open sig) hX
  obtain ⟨D,M,hD,hM,hi,hb⟩ := spatial_disk_control p ell hell hr hball heta hsig
  exact (hb X (mem_closedBall_self (by positivity))).1

end RWZ.ExteriorCollar
