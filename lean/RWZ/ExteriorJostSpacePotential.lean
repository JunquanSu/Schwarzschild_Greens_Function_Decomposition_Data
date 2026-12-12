import RWZ.ExteriorJostSpaceGeometry

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Metric Complex
open scoped Topology

noncomputable def linePoint (X : ℂ) (σ u : ℝ) : ℂ := X-speed σ*(u:ℂ)
noncomputable def basePotential (p : Parity) (ell : ℕ) (X : ℂ) (σ u : ℝ) : ℂ :=
  -exteriorPotential p ell (linePoint X σ u)

theorem line_point_re (X : ℂ) (σ u : ℝ) : (linePoint X σ u).re = X.re := by
  simp [linePoint,speed,Complex.mul_re,Complex.mul_im]

theorem line_point_difference (X : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ℝ) :
    ‖linePoint X σ u-X‖ = |u| := by
  rw [show linePoint X σ u-X = -speed σ*(u:ℂ) by unfold linePoint; ring,
    norm_mul,norm_neg,speed_norm hσ,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem base_potential_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X : ℂ} (hX : 0 < X.re) (σ : ℝ) : Continuous (basePotential p ell X σ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hr : linePoint X σ u ∈ exteriorAnalyticDomain := by
    left
    change 0 < (linePoint X σ u).re
    rwa [line_point_re]
  exact (ContinuousAt.comp (f := fun u : ℝ => linePoint X σ u)
    (exterior_potential_analytic p ell hell _ hr).continuousAt
    (by unfold linePoint; fun_prop)).neg

theorem base_potential_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ u : ℝ) :
    DifferentiableOn ℂ (fun X => basePotential p ell X σ u) exteriorRightHalfPlane := by
  intro X hX
  have hr : linePoint X σ u ∈ exteriorAnalyticDomain := by
    left
    change 0 < (linePoint X σ u).re
    rwa [line_point_re]
  have hp : DifferentiableAt ℂ (fun Y : ℂ => linePoint Y σ u) X := by
    unfold linePoint
    fun_prop
  exact (DifferentiableAt.comp (f := fun Y : ℂ => linePoint Y σ u)
    (g := exteriorPotential p ell) X
    (exterior_potential_analytic p ell hell _ hr).differentiableAt hp).neg.differentiableWithinAt

theorem compact_complex_bound {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsCompact S) (hn : S.Nonempty) (F : α → ℂ) (hc : ContinuousOn F S) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ S, ‖F z‖ ≤ M := by
  obtain ⟨z,hz,hmax⟩ := hS.exists_isMaxOn (f := fun z => ‖F z‖) hn hc.norm
  refine ⟨‖F z‖+1,by positivity,?_⟩
  intro y hy
  exact (hmax hy).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))

theorem base_potential_compact_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {w : ℂ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hball : closedBall w (2*r) ⊆ exteriorRightHalfPlane) (σ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ X ∈ closedBall w (2*r), ∀ u : ℝ,
      |u| ≤ B → ‖basePotential p ell X σ u‖ ≤ M := by
  let S := closedBall w (2*r) ×ˢ Icc (-B) B
  have hS : IsCompact S := (isCompact_closedBall w (2*r)).prod isCompact_Icc
  have hn : S.Nonempty := by
    refine ⟨(w,0),mem_closedBall_self (by positivity),?_⟩
    change -B ≤ (0:ℝ) ∧ (0:ℝ) ≤ B
    constructor <;> linarith
  have hc : ContinuousOn (fun z : ℂ×ℝ => basePotential p ell z.1 σ z.2) S := by
    have hm : MapsTo (fun z : ℂ×ℝ => linePoint z.1 σ z.2) S exteriorAnalyticDomain := by
      intro z hz
      left
      change 0 < (linePoint z.1 σ z.2).re
      rw [line_point_re]
      exact hball hz.1
    have hp : Continuous (fun z : ℂ×ℝ => linePoint z.1 σ z.2) := by unfold linePoint; fun_prop
    have hQ : ContinuousOn (exteriorPotential p ell) exteriorAnalyticDomain :=
      (exterior_potential_analytic p ell hell).continuousOn
    have hQp : ContinuousOn (fun z : ℂ×ℝ => exteriorPotential p ell (linePoint z.1 σ z.2)) S :=
      ContinuousOn.comp (f := fun z : ℂ×ℝ => linePoint z.1 σ z.2)
        (g := exteriorPotential p ell) hQ hp.continuousOn hm
    exact hQp.neg
  obtain ⟨M,hM,hbound⟩ := compact_complex_bound hS hn
    (fun z : ℂ×ℝ => basePotential p ell z.1 σ z.2) hc
  refine ⟨M,hM,?_⟩
  intro X hX u hu
  have hXu : (X,u) ∈ S := ⟨hX,(abs_le.mp hu).1,(abs_le.mp hu).2⟩
  exact hbound (X,u) hXu

/-- Local uniform L1 domination on an actual complex spatial disk. The
majorant is constructed from the proved compact image and physical tail;
it is not a hypothesis about a desired Jost solution. -/
theorem base_potential_disk_majorant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall w (2*r) ⊆ exteriorRightHalfPlane)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ D : ℝ, 0 < D ∧ ∀ X ∈ closedBall w (2*r), ∀ u : ℝ,
      ‖basePotential p ell X σ u‖ ≤ D/(1+u^2) := by
  obtain ⟨R,hR,hdom⟩ := right_far_domain
  obtain ⟨A,hA,hq⟩ := exterior_physical_tail p ell hell
  let H := ‖w‖+2*r
  let B := 2*(R+H+1)
  have hH : 0 < H := by dsimp [H]; positivity
  have hB : 1 < B := by dsimp [B]; linarith
  obtain ⟨M,hM,hcompact⟩ := base_potential_compact_bound p ell hell hr (by linarith : 0 ≤ B) hball σ
  refine ⟨M*(1+B^2)+8*A,by positivity,?_⟩
  intro X hX u
  have hXre : 0 < X.re := hball hX
  have hXnorm : ‖X‖ ≤ H := by
    have hn := norm_add_le (X-w) w
    have hd : ‖X-w‖ ≤ 2*r := by simpa only [mem_closedBall,dist_eq_norm] using hX
    rw [sub_add_cancel] at hn
    dsimp [H]
    linarith
  have hden : 0 < 1+u^2 := by positivity
  by_cases hu : |u| ≤ B
  · apply (hcompact X hX u hu).trans
    apply (le_div_iff₀ hden).mpr
    have hu2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at hu2
    have hm := mul_le_mul_of_nonneg_left hu2 hM.le
    nlinarith
  · have huB : B < |u| := not_le.mp hu
    have hu0 : 0 < |u| := by linarith
    have hu2 : 0 < u^2 := sq_pos_of_ne_zero (abs_pos.mp hu0)
    have hn : |u| ≤ ‖linePoint X σ u‖+H := by
      have ht := norm_sub_le (linePoint X σ u) X
      rw [line_point_difference X hσ u] at ht
      linarith
    have hnR : R ≤ ‖linePoint X σ u‖ := by dsimp [B] at huB; linarith
    have hn2 : |u|/2 ≤ ‖linePoint X σ u‖ := by dsimp [B] at huB; linarith
    have hn0 : 0 < ‖linePoint X σ u‖ := by linarith
    have hfar : linePoint X σ u ∈ exteriorFarDomain :=
      hdom _ (by rw [line_point_re]; exact hXre.le) hnR
    have hfour : ‖basePotential p ell X σ u‖ ≤ 4*A/u^2 := by
      rw [basePotential,norm_neg]
      apply (hq _ hfar).trans
      apply (div_le_div_iff₀ (sq_pos_of_pos hn0) hu2).mpr
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ |u|/2) hn2 2
      rw [div_pow,sq_abs] at hs
      have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*A)
      norm_num at hm
      nlinarith
    apply hfour.trans
    apply (div_le_div_iff₀ hu2 hden).mpr
    have hu1 : 1 ≤ u^2 := by have hh : 1 < |u| := hB.trans huB; nlinarith [sq_abs u]
    have hm := mul_nonneg hA.le (sub_nonneg.mpr hu1)
    have hmp := mul_nonneg (mul_nonneg hM.le (by positivity : 0 ≤ 1+B^2)) (sq_nonneg u)
    nlinarith

end RWZ.ExteriorJost
