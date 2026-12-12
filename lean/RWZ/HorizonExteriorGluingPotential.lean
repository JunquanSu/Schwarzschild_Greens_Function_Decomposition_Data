import RWZ.HorizonExteriorGluingGerm
import RWZ.ExteriorInversePotential
import RWZ.HorizonArcPhysical

/-! Both actual parity potentials on the genuine cross-axis inverse germ.
The extra Zerilli pole is excluded from positive real rho, not omitted. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_germ_z_denominator {ρ : ℂ} (hρ : 0<ρ.re)
    {lam : ℝ} (hlam : 0<lam) : 2*(lam:ℂ)*ρ+3≠0 := by
  intro he
  have hh := congrArg Complex.re he
  norm_num at hh
  nlinarith [mul_pos hlam hρ]

theorem horizon_exterior_germ_potential_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (hp : ∀ X∈U, 0<(g X).re) :
    AnalyticOnNhd ℂ (fun X => exteriorRadialQ p ell (g X)) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro X hX
  have hd := (hg X hX).differentiableAt
  have hn : g X≠0 := by
    intro he
    have hh := hp X hX
    rw [he] at hh
    simpa using hh
  apply DifferentiableAt.differentiableWithinAt
  cases p with
  | axial =>
    change DifferentiableAt ℂ (fun Y => (g Y-1)*((multipoleL ell:ℂ)*g Y-3)/(g Y)^4) X
    exact ((hd.sub_const 1).mul ((hd.const_mul (multipoleL ell:ℂ)).sub_const 3)).div
      (hd.pow 4) (pow_ne_zero 4 hn)
  | polar =>
    have hl : 0<(multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    have hz := horizon_exterior_germ_z_denominator (hp X hX) hl
    change DifferentiableAt ℂ (fun Y => complexZerilliPotential ((multipoleL ell-2)/2) (g Y)) X
    unfold complexZerilliPotential
    apply DifferentiableAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (pow_ne_zero 4 hn) (pow_ne_zero 2 hz)

/-- Same actual cross-axis germ for BOTH physical potentials. The physical
periodic horizon input and nonperiodic exterior input agree locally because
their radial branches were separately identified, not because exp X agrees. -/
theorem horizon_exterior_axis_physical_germ {y : ℝ} (hy : y∈Ioo (-Real.pi) Real.pi) :
    ∃ (r : ℝ) (g : ℂ → ℂ), 0<r ∧
      AnalyticOnNhd ℂ g (Metric.ball ((y:ℂ)*Complex.I) r) ∧
      g ((y:ℂ)*Complex.I)=horizonExteriorAxisRho y ∧
      (∀ X∈Metric.ball ((y:ℂ)*Complex.I) r,
        X.im∈Ioo (-Real.pi) Real.pi ∧ 0<(g X).re ∧
        g X-1∈Complex.slitPlane ∧ exteriorComplexTortoise (g X)=X ∧
        (X.re<0 → g X=physicalComplexRho (-Complex.exp X)) ∧
        (0<X.re → g X=exteriorComplexRho X)) ∧
      ∀ (p : Parity) (ell : ℕ), 2≤ell →
        AnalyticOnNhd ℂ (fun X => exteriorRadialQ p ell (g X))
          (Metric.ball ((y:ℂ)*Complex.I) r) ∧
        ∀ X∈Metric.ball ((y:ℂ)*Complex.I) r,
          (X.re<0 → exteriorRadialQ p ell (g X)=horizonArcPotentialSeries p ell (-Complex.exp X)) ∧
          (0<X.re → exteriorRadialQ p ell (g X)=exteriorPotential p ell X) := by
  obtain ⟨r,g,hr,hg,hg0,hspec⟩ := horizon_exterior_axis_germ_exists hy
  refine ⟨r,g,hr,hg,hg0,?_,?_⟩
  · intro X hX
    have h := hspec X hX
    exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · intro p ell hell
    refine ⟨horizon_exterior_germ_potential_analytic p ell hell isOpen_ball hg
      (fun X hX => (hspec X hX).2.1),?_⟩
    intro X hX
    have h := hspec X hX
    constructor
    · intro hleft
      have he := h.2.2.2.2.2.1 hleft
      cases p <;> simp only [exteriorRadialQ,horizonArcPotentialSeries,
        physicalComplexRW,physicalComplexZerilli,he]
    · intro hright
      have he := h.2.2.2.2.2.2 hright
      rw [he,exteriorPotential,exterior_analytic_rho_right X hright]

end RWZ
