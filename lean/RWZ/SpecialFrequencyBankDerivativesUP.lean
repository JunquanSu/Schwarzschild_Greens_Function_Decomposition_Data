import RWZ.SpecialFrequencyBankDerivativesGeometry

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1400000

/-- Same actual finite propagator; the far/descent second row has already
been converted from U_X/(-s) to physical U_X in bankDerivativeSeed. -/
noncomputable def bankDerivativeUPState (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  physicalRadialPropagator (physicalPotential p ell) s 1 X (bankDerivativeSeed p ell σ s)

theorem bank_derivative_seed_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ}
    (hsd : s ∈ ExteriorCollar.dampingDomain bankDerivativeTilt σ)
    (hs : s ≠ 0) (hv : 0 ≤ (ExteriorJost.damping s σ).re) :
    bankDerivativeSeed p ell σ s =
      (ExteriorJost.outgoingJost p ell 1 σ s 0,ExteriorJost.outgoingPrime p ell 1 σ s 0) := by
  have he := ExteriorCollar.descent_physical_closed_bank p ell hell
    (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ) ≤ 1) bank_derivative_height
    (bank_derivative_admissible hσ).2.2.1 hσ hsd hs hv bank_derivative_height_positive.le
  dsimp [bankDerivativeSeed,bankDerivativeDescent]
  rw [he,ExteriorCollar.verticalState,ExteriorCollar.descent_endpoint]
  norm_num only [Complex.ofReal_one]
  have hp : exteriorRayPoint 1 0 σ 0 = (1:ℂ) := by simp [exteriorRayPoint]
  rw [←hp,ExteriorJost.spatial_jost_ray,
    (ExteriorJost.spatial_jost_derivative_ray p ell hell (by norm_num : (0:ℝ)<1) hσ hs hv 0).deriv]
  refine Prod.ext rfl ?_
  rw [mul_comm,div_mul_cancel₀ _ (neg_ne_zero.mpr hs)]

theorem bank_derivative_UP_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ}
    (hsd : s ∈ ExteriorCollar.dampingDomain bankDerivativeTilt σ)
    (hs : s ≠ 0) (hv : 0 ≤ (ExteriorJost.damping s σ).re) (X : ℝ) :
    bankDerivativeUPState p ell σ s X = ContinuedUP.state p ell σ s X := by
  unfold bankDerivativeUPState ContinuedUP.state
  rw [bank_derivative_seed_overlap p ell hell hσ hsd hs hv]

theorem bank_derivative_UP_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => bankDerivativeUPState p ell σ s X)
      (ExteriorCollar.dampingDomain bankDerivativeTilt σ) := by
  have hP := physical_radial_propagator_entire (physical_potential_properties p ell hell).1 1 X
  have hc (v : RadialState) : Differentiable ℂ (fun s => physicalRadialPropagator (physicalPotential p ell) s 1 X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  intro s hs
  have hS := bank_derivative_seed_analytic p ell hell hσ s hs
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hS
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hS
  have hh := (h0.smul ((hc (1,0)).analyticAt s)).add
    (h1.smul ((hc (0,1)).analyticAt s))
  convert hh using 1
  funext t
  exact physical_radial_propagator_columns (physicalPotential p ell) t 1 X _ _

theorem bank_derivative_UP_disk (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => bankDerivativeUPState p ell σ s X) (closedBall (-4:ℂ) (1/8:ℝ)) :=
  (bank_derivative_UP_analytic p ell hell hσ X).mono (bank_derivative_disk_subset hσ)

theorem bank_derivative_UP_at_AS (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    bankDerivativeUPState p ell σ (-4) X = ContinuedUP.state p ell σ (-4) X := by
  apply bank_derivative_UP_overlap p ell hell hσ
  · change 0 < (ExteriorCollar.damping (-4) bankDerivativeTilt σ).re
    rw [bank_derivative_AS_damping]; norm_num
  · norm_num
  · simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]

theorem bank_derivative_UP_eventually (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    (fun s => bankDerivativeUPState p ell σ s X) =ᶠ[𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ)]
      (fun s => ContinuedUP.state p ell σ s X) := by
  have hb : ball (-4:ℂ) (1/8:ℝ) ∈ 𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ) :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8)))
  filter_upwards [hb,self_mem_nhdsWithin] with s hball hs
  have hsd := bank_derivative_disk_subset hσ (ball_subset_closedBall hball)
  have hs0 : s ≠ 0 := by intro he; simp [ExteriorCollar.dampingDomain,ExteriorCollar.damping,he] at hsd
  exact bank_derivative_UP_overlap p ell hell hσ hsd hs0 hs.le X

/-- Actual AS bank-frequency derivative of BOTH physical UP state rows,
with no derivative/analyticity premise supplied by the caller. -/
theorem bank_derivative_actual_UP (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    HasDerivWithinAt (fun s => ContinuedUP.state p ell σ s X)
      (deriv (fun s => bankDerivativeUPState p ell σ s X) (-4))
      (ExteriorJost.rayDampingDomain σ) (-4) := by
  have ha := bank_derivative_UP_disk p ell hell hσ X (-4) (by simp)
  exact ha.differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    (bank_derivative_UP_eventually p ell hell hσ X).symm (bank_derivative_UP_at_AS p ell hell hσ X).symm

end RWZ
#print axioms RWZ.bank_derivative_actual_UP
