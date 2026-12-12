import RWZ.HorizonExteriorStatePotential
import RWZ.PhysicalIncidence
import RWZ.ExteriorJostSpaceODE

/-! The actual right H state, constructed from the normalized physical
Jost columns and the ACTUAL real-anchor incidence coefficients. No family
identification or state equality is passed as a hypothesis. -/
namespace RWZ
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

noncomputable def horizonExteriorStateRightH (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s X : ℂ) : ℂ :=
  PhysicalIncidence.Ainc p ell hell σ s*spatialJost p ell (-σ) (-s) X+
    PhysicalIncidence.Aref p ell hell σ s*spatialJost p ell σ s X

noncomputable def horizonExteriorStateRightFirst (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s X : ℂ) : ℂ :=
  PhysicalIncidence.Ainc p ell hell σ s*deriv (spatialJost p ell (-σ) (-s)) X+
    PhysicalIncidence.Aref p ell hell σ s*deriv (spatialJost p ell σ s) X

theorem horizon_exterior_state_right_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s≠0)
    (hd : 0≤(damping s σ).re) :
    AnalyticOnNhd ℂ (horizonExteriorStateRightH p ell hell σ s) exteriorRightHalfPlane := by
  have hdm : 0≤(damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  intro X hX
  exact (analyticAt_const.mul (spatial_jost_holomorphic p ell hell
    (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs) hdm X hX)).add
    (analyticAt_const.mul (spatial_jost_holomorphic p ell hell hσ hs hd X hX))

theorem horizon_exterior_state_right_derivative (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s X : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s≠0)
    (hd : 0≤(damping s σ).re) (hX : 0<X.re) :
    HasDerivAt (horizonExteriorStateRightH p ell hell σ s)
      (horizonExteriorStateRightFirst p ell hell σ s X) X := by
  have hdm : 0≤(damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  exact (((spatial_jost_holomorphic p ell hell (RightJost.opposite_direction hσ)
    (neg_ne_zero.mpr hs) hdm X hX).differentiableAt.hasDerivAt).const_mul _).add
    (((spatial_jost_holomorphic p ell hell hσ hs hd X hX).differentiableAt.hasDerivAt).const_mul _)

theorem horizon_exterior_state_right_system (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s X : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s≠0)
    (hd : 0≤(damping s σ).re) (hX : 0<X.re) :
    HasDerivAt (horizonExteriorStateRightH p ell hell σ s)
      (horizonExteriorStateRightFirst p ell hell σ s X) X ∧
    HasDerivAt (horizonExteriorStateRightFirst p ell hell σ s)
      ((s^2+horizonExteriorStateQ p ell X)*horizonExteriorStateRightH p ell hell σ s X) X := by
  have hdm : 0≤(damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  have hm := spatial_jost_ode p ell hell hX (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs) hdm
  have hp := spatial_jost_ode p ell hell hX hσ hs hd
  have hh := (hm.const_mul (PhysicalIncidence.Ainc p ell hell σ s)).add
    (hp.const_mul (PhysicalIncidence.Aref p ell hell σ s))
  refine ⟨horizon_exterior_state_right_derivative p ell hell hσ hs hd hX,?_⟩
  convert hh using 1
  unfold horizonExteriorStateRightH
  rw [horizon_exterior_state_q_right p ell hX,neg_sq]
  ring

/-- Both rows agree with the UNCHANGED globally continued canonical
horizon state at every positive real point. Coefficients are not free. -/
theorem horizon_exterior_state_right_real_rows (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s≠0)
    (hd : 0≤(damping s σ).re) {X : ℝ} (hX : 0<X) :
    horizonExteriorStateRightH p ell hell σ s (X:ℂ)=
      (ContinuedUP.incoming p ell hell s).value X ∧
    horizonExteriorStateRightFirst p ell hell σ s (X:ℂ)=
      deriv (ContinuedUP.incoming p ell hell s).value X := by
  have hdm : 0≤(damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  have hc := PhysicalIncidence.connection_rows p ell hell hσ hs hd X
  rw [ContinuedUP.value_eq_spatial p ell hell hσ hs hd hX,
    ContinuedUP.first_eq_spatial p ell hell hσ hs hd hX,
    ContinuedUP.value_eq_spatial p ell hell (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs) hdm hX,
    ContinuedUP.first_eq_spatial p ell hell (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs) hdm hX] at hc
  exact ⟨hc.1.symm,hc.2.symm⟩

/-- Explicit common real canonical object used by the left state too. -/
theorem horizon_exterior_state_right_canonical_rows (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s≠0)
    (hd : 0≤(damping s σ).re) {X : ℝ} (hX : 0<X) :
    horizonExteriorStateRightH p ell hell σ s (X:ℂ)=canonicalHorizon (horizonArcExpansion p ell hell) s X ∧
    horizonExteriorStateRightFirst p ell hell σ s (X:ℂ)=
      deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X := by
  simpa only [PhysicalIncidence.incoming_eq_old_horizon,RightJost.horizonValue] using
    horizon_exterior_state_right_real_rows p ell hell hσ hs hd hX

end RWZ
