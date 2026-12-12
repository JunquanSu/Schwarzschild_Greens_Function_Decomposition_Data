import RWZ.ExteriorCollarSpaceGeometry

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Metric Complex
open scoped Topology

noncomputable def spatialPotential (p : Parity) (ell : ℕ) (X : ℂ) (eta sig u : ℝ) : ℂ :=
  (speed eta sig)^2*exteriorPotential p ell (forwardPoint X eta sig |u|)

theorem spatial_potential_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X : ℂ} {eta sig : ℝ} (hX : X ∈ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    Continuous (spatialPotential p ell X eta sig) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact continuousAt_const.mul (ContinuousAt.comp
    (f := fun t : ℝ => forwardPoint X eta sig |t|)
    (exterior_potential_analytic p ell hell _ (forward_domain hX heta hsig (abs_nonneg u))).continuousAt
    (by unfold forwardPoint; fun_prop))

theorem spatial_potential_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {eta sig : ℝ} (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (u : ℝ) :
    DifferentiableOn ℂ (fun X => spatialPotential p ell X eta sig u) (spatialDomain sig) := by
  intro X hX
  have hp : DifferentiableAt ℂ (fun Y : ℂ => forwardPoint Y eta sig |u|) X := by
    unfold forwardPoint
    fun_prop
  exact (differentiableAt_const _).mul (DifferentiableAt.comp
    (f := fun Y : ℂ => forwardPoint Y eta sig |u|) (g := exteriorPotential p ell) X
    (exterior_potential_analytic p ell hell _ (forward_domain hX heta hsig (abs_nonneg u))).differentiableAt hp)
    |>.differentiableWithinAt

theorem spatial_potential_compact_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {w : ℂ} {r T eta sig : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    (hball : closedBall w (2*r) ⊆ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    ∃ M : ℝ, 0 < M ∧ ∀ X ∈ closedBall w (2*r), ∀ u : ℝ,
      |u| ≤ T → ‖spatialPotential p ell X eta sig u‖ ≤ M := by
  let S := closedBall w (2*r) ×ˢ Icc (-T) T
  have hS : IsCompact S := (isCompact_closedBall w (2*r)).prod isCompact_Icc
  have hn : S.Nonempty := by
    refine ⟨(w,0),mem_closedBall_self (by positivity),?_⟩
    exact ⟨neg_nonpos.mpr hT,hT⟩
  have hm : MapsTo (fun z : ℂ×ℝ => forwardPoint z.1 eta sig |z.2|) S exteriorAnalyticDomain :=
    fun z hz => forward_domain (hball hz.1) heta hsig (abs_nonneg z.2)
  have hc : ContinuousOn (fun z : ℂ×ℝ => spatialPotential p ell z.1 eta sig z.2) S := by
    have hp : Continuous (fun z : ℂ×ℝ => forwardPoint z.1 eta sig |z.2|) := by unfold forwardPoint; fun_prop
    exact continuousOn_const.mul (ContinuousOn.comp
      (f := fun z : ℂ×ℝ => forwardPoint z.1 eta sig |z.2|) (g := exteriorPotential p ell)
      (exterior_potential_analytic p ell hell).continuousOn hp.continuousOn hm)
  obtain ⟨M,hM,hb⟩ := ExteriorJost.compact_complex_bound hS hn
    (fun z : ℂ×ℝ => spatialPotential p ell z.1 eta sig z.2) hc
  exact ⟨M,hM,fun X hX u hu => hb (X,u) ⟨hX,(abs_le.mp hu).1,(abs_le.mp hu).2⟩⟩

/-- The disk majorant is obtained from actual compact potential values
and the actual glued far tail. No spatial Jost estimate is a premise. -/
theorem spatial_potential_disk_majorant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {w : ℂ} {r eta sig : ℝ} (hr : 0 < r)
    (hball : closedBall w (2*r) ⊆ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    ∃ D : ℝ, 0 < D ∧ ∀ X ∈ closedBall w (2*r), ∀ u : ℝ,
      ‖spatialPotential p ell X eta sig u‖ ≤ D/(1+u^2) := by
  obtain ⟨R,hR,hdom⟩ := ExteriorJost.right_far_domain
  obtain ⟨A,hA,hq⟩ := exterior_physical_tail p ell hell
  let H := ‖w‖+2*r
  let T := 2*(R+H+1)
  have hH : 0 < H := by dsimp [H]; positivity
  have hT : 1 < T := by dsimp [T]; linarith
  obtain ⟨M,hM,hcompact⟩ := spatial_potential_compact_bound p ell hell hr
    (by linarith : 0 ≤ T) hball heta hsig
  refine ⟨M*(1+T^2)+32*A,by positivity,?_⟩
  intro X hX u
  have hXnorm : ‖X‖ ≤ H := by
    have hn := norm_add_le (X-w) w
    have hd : ‖X-w‖ ≤ 2*r := by simpa only [mem_closedBall,dist_eq_norm] using hX
    rw [sub_add_cancel] at hn
    dsimp [H]
    linarith
  have hden : 0 < 1+u^2 := by positivity
  by_cases hu : |u| ≤ T
  · apply (hcompact X hX u hu).trans
    apply (le_div_iff₀ hden).mpr
    have hu2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at hu2
    have hm := mul_le_mul_of_nonneg_left hu2 hM.le
    nlinarith
  · have huT : T < |u| := not_le.mp hu
    have hu0 : 0 < |u| := by linarith
    have hu2 : 0 < u^2 := sq_pos_of_ne_zero (abs_pos.mp hu0)
    have hn : |u| ≤ ‖forwardPoint X eta sig |u|‖+H := by
      have ht := (forward_difference X eta hsig |u|).trans (norm_sub_le (forwardPoint X eta sig |u|) X)
      rw [abs_abs] at ht
      linarith
    have hnR : R ≤ ‖forwardPoint X eta sig |u|‖ := by dsimp [T] at huT; linarith
    have hn2 : |u|/2 ≤ ‖forwardPoint X eta sig |u|‖ := by dsimp [T] at huT; linarith
    have hn0 : 0 < ‖forwardPoint X eta sig |u|‖ := by linarith
    have hfar := forward_large_far (hball hX) heta hsig (abs_nonneg u) hdom hnR
    have hfour : ‖exteriorPotential p ell (forwardPoint X eta sig |u|)‖ ≤ 4*A/u^2 := by
      apply (hq _ hfar).trans
      apply (div_le_div_iff₀ (sq_pos_of_pos hn0) hu2).mpr
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ |u|/2) hn2 2
      rw [div_pow,sq_abs] at hs
      have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*A)
      norm_num at hm
      nlinarith
    have hv2 : ‖speed eta sig‖^2 ≤ 4 := by
      have hh := pow_le_pow_left₀ (norm_nonneg (speed eta sig)) (speed_norm_upper heta hsig) 2
      norm_num at hh ⊢
      exact hh
    have h16 : ‖spatialPotential p ell X eta sig u‖ ≤ 16*A/u^2 := by
      rw [spatialPotential,norm_mul,norm_pow]
      exact (mul_le_mul hv2 hfour (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    apply h16.trans
    apply (div_le_div_iff₀ hu2 hden).mpr
    have hu1 : 1 ≤ u^2 := by have hh : 1 < |u| := hT.trans huT; nlinarith [sq_abs u]
    have hm := mul_nonneg hA.le (sub_nonneg.mpr hu1)
    have hmp := mul_nonneg (mul_nonneg hM.le (by positivity : 0 ≤ 1+T^2)) (sq_nonneg u)
    nlinarith

end RWZ.ExteriorCollar
