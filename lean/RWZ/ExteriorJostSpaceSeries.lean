import RWZ.ExteriorJostSpaceL1

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Metric
open scoped Topology

theorem spatial_term_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ∀ n x, DifferentiableOn ℂ (fun X => term (basePotential p ell X σ) z n x) exteriorRightHalfPlane := by
  intro n
  induction n with
  | zero => intro x; exact differentiableOn_const (1:ℂ)
  | succ n ih =>
    intro x X hX
    obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball exterior_right_halfplane_open hX
    obtain ⟨D,M,hD,hM,hB,hcontrol⟩ := base_disk_control p ell hell hr hball hσ
    let F : ℂ → ℝ → ℂ := fun Y u => complexHorizonKernel z x u*basePotential p ell Y σ u*
      term (basePotential p ell Y σ) z n u
    let A := (M/‖z‖)^n/‖z‖
    have hm (Y : ℂ) (hY : Y ∈ exteriorRightHalfPlane) : AEStronglyMeasurable (F Y) := by
      have hi := base_potential_integrable p ell hell hY hσ
      exact (((complex_horizon_kernel_continuous_right z x).aestronglyMeasurable.mul
        hi.aestronglyMeasurable).mul (term_control hz hz0 hi n).1.aestronglyMeasurable)
    have hdiff (u : ℝ) : DifferentiableOn ℂ (fun Y => F Y u) exteriorRightHalfPlane :=
      ((differentiableOn_const (complexHorizonKernel z x u)).mul
        (base_potential_holomorphic p ell hell σ u)).mul (ih u)
    have hb (Y : ℂ) (hY : Y ∈ closedBall X (2*r)) (u : ℝ) :
        ‖F Y u‖ ≤ A*(D/(1+u^2)) := by
      have hi := (hcontrol Y hY).1
      have hmass := (hcontrol Y hY).2.1
      have hw := (hcontrol Y hY).2.2 u
      have ht : ‖term (basePotential p ell Y σ) z n u‖ ≤ (M/‖z‖)^n := by
        apply ((term_control hz hz0 hi n).2 u).trans
        exact pow_le_pow_left₀ (by have := mass_nonneg (basePotential p ell Y σ); positivity)
          (div_le_div_of_nonneg_right hmass (norm_nonneg _)) n
      dsimp [F]
      rw [norm_mul,norm_mul]
      calc
        _ ≤ ((1/‖z‖)*(D/(1+u^2)))*(M/‖z‖)^n := mul_le_mul
          (mul_le_mul (complex_horizon_kernel_bound hz hz0 x u) hw (norm_nonneg _) (by positivity))
          ht (norm_nonneg _) (by positivity)
        _ = _ := by dsimp [A]; ring
    exact (complex_horizon_integral_differentiable exterior_right_halfplane_open hr hball
      hm hdiff (hB.const_mul A) hb).differentiableWithinAt

/-- Spatial holomorphy of the ACTUAL ordered sum on the whole exterior
right halfplane. Local uniform factorial estimates supply convergence. -/
theorem spatial_envelope_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (x : ℝ) :
    DifferentiableOn ℂ (fun X => envelope (basePotential p ell X σ) z x) exteriorRightHalfPlane := by
  intro X hX
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball exterior_right_halfplane_open hX
  obtain ⟨D,M,hD,hM,hB,hcontrol⟩ := base_disk_control p ell hell hr hball hσ
  let U := ball X r
  have hU : IsOpen U := isOpen_ball
  have hsub : U ⊆ exteriorRightHalfPlane :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun Y => term (basePotential p ell Y σ) z n x) U :=
    (spatial_term_holomorphic p ell hell hσ hz hz0 n x).mono hsub
  have hb (n : ℕ) (Y : ℂ) (hY : Y ∈ U) :
      ‖term (basePotential p ell Y σ) z n x‖ ≤ (M/‖z‖)^n/(n.factorial:ℝ) := by
    have hYb : Y ∈ closedBall X (2*r) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hY
    have hi := (hcontrol Y hYb).1
    have hc := base_potential_continuous p ell hell (hsub hY) σ
    apply (term_uniform_bound hz hz0 hi hc n x).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by have := mass_nonneg (basePotential p ell Y σ); positivity)
      (div_le_div_of_nonneg_right (hcontrol Y hYb).2.1 (norm_nonneg _)) n
  have he := Complex.differentiableOn_tsum_of_summable_norm
    (Real.summable_pow_div_factorial (M/‖z‖)) hdiff hU hb
  exact (he.differentiableAt (hU.mem_nhds (mem_ball_self hr))).differentiableWithinAt

noncomputable def spatialJost (p : Parity) (ell : ℕ) (σ : ℝ) (s X : ℂ) : ℂ :=
  Complex.exp (-s*X)*envelope (basePotential p ell X σ) (damping s σ) 0

theorem spatial_jost_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s : ℂ} (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    AnalyticOnNhd ℂ (spatialJost p ell σ s) exteriorRightHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ exterior_right_halfplane_open
  exact (by fun_prop : DifferentiableOn ℂ (fun X => Complex.exp (-s*X)) _).mul
    (spatial_envelope_holomorphic p ell hell hσ hd (damping_ne_zero hs hσ) 0)

end RWZ.ExteriorJost
