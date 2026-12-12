import RWZ.ExteriorJostBoundaryApproach

namespace RWZ.RightJost
open RWZ.ExteriorJost Set Filter Complex
open scoped Topology

theorem opposite_direction {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> norm_num

theorem opposite_damping (s : ℂ) (σ : ℝ) :
    damping (-s) (-σ) = damping s σ := by
  unfold damping speed
  push_cast
  ring

noncomputable def value (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  spatialJost p ell σ s (X:ℂ)

noncomputable def first (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  deriv (spatialJost p ell σ s) (X:ℂ)

theorem value_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (value p ell σ s) (first p ell σ s X) X :=
  ((spatial_jost_holomorphic p ell hell hσ hs hd (X:ℂ) hX).differentiableAt.hasDerivAt).comp_ofReal

theorem first_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (first p ell σ s)
      ((s^2+(physicalPotential p ell X:ℂ))*value p ell σ s X) X := by
  have ho := (spatial_jost_ode p ell hell (X := (X:ℂ)) hX hσ hs hd).comp_ofReal
  simpa only [exterior_potential_real p ell hell X hX,value,first] using ho

noncomputable def basisW (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  RWZ.wronskian (value p ell (-σ) (-s) X) (first p ell (-σ) (-s) X)
    (value p ell σ s X) (first p ell σ s X)

theorem basisW_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (basisW p ell σ s) 0 X := by
  have hdm : 0 ≤ (damping (-s) (-σ)).re := by rwa [opposite_damping]
  have hf := value_hasDerivAt p ell hell (opposite_direction hσ) (neg_ne_zero.mpr hs) hdm hX
  have hff := first_hasDerivAt p ell hell (opposite_direction hσ) (neg_ne_zero.mpr hs) hdm hX
  have hg := value_hasDerivAt p ell hell hσ hs hd hX
  have hgg := first_hasDerivAt p ell hell hσ hs hd hX
  convert (hf.mul hgg).sub (hg.mul hff) using 1
  dsimp [basisW,RWZ.wronskian]
  ring

theorem basisW_constant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    basisW p ell σ s X = basisW p ell σ s Y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun _ hZ => (basisW_hasDerivAt p ell hell hσ hs hd hZ).differentiableAt.differentiableWithinAt)
    (fun _ hZ => (basisW_hasDerivAt p ell hell hσ hs hd hZ).deriv) hX hY

theorem normalized_wronskian (s a f fp g gp : ℂ) (hs : s ≠ 0) (ha : a ≠ 0) :
    RWZ.wronskian f fp g gp =
      -s*((f/a)*(gp/(-s*a⁻¹))+(g/a⁻¹)*(fp/(s*a))) := by
  unfold RWZ.wronskian
  field_simp [hs,ha]
  ring

theorem basisW_normalized (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ)
    (hs : s ≠ 0) (X : ℝ) :
    basisW p ell σ s X = -s*(
      (value p ell (-σ) (-s) X/Complex.exp (s*(X:ℂ)))*
        (first p ell σ s X/(-s*Complex.exp (-s*(X:ℂ))))+
      (value p ell σ s X/Complex.exp (-s*(X:ℂ)))*
        (first p ell (-σ) (-s) X/(s*Complex.exp (s*(X:ℂ))))) := by
  simpa only [neg_mul,Complex.exp_neg] using
    normalized_wronskian s (Complex.exp (s*(X:ℂ))) _ _ _ _ hs (Complex.exp_ne_zero _)

theorem basisW_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (basisW p ell σ s) atTop (𝓝 (-2*s)) := by
  have hdm : 0 ≤ (damping (-s) (-σ)).re := by rwa [opposite_damping]
  have hp := spatial_real_unit_rows p ell hell hσ hs hd
  have hm := spatial_real_unit_rows p ell hell (opposite_direction hσ) (neg_ne_zero.mpr hs) hdm
  simp only [neg_neg,neg_mul] at hm
  have ht := ((hm.1.mul hp.2).add (hp.1.mul hm.2)).const_mul (-s)
  have he : -s*((1:ℂ)*1+1*1) = -2*s := by ring
  rw [he] at ht
  exact ht.congr' (Eventually.of_forall (fun X => (basisW_normalized p ell σ s hs X).symm))

theorem basisW_eq (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    basisW p ell σ s X = -2*s := by
  have hc : Tendsto (basisW p ell σ s) atTop (𝓝 (basisW p ell σ s X)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hY
    exact (basisW_constant p ell hell hσ hs hd hY hX).symm
  exact tendsto_nhds_unique hc (basisW_limit p ell hell hσ hs hd)

theorem basisW_ne_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    basisW p ell σ s X ≠ 0 := by
  rw [basisW_eq p ell hell hσ hs hd hX]
  exact mul_ne_zero (by norm_num) hs

end RWZ.RightJost
