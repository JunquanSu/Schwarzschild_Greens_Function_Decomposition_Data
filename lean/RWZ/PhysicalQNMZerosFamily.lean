import RWZ.PhysicalIncidenceProjectorIncidence
import RWZ.PhysicalIncidenceFrequency
import RWZ.ZeroDisk

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric
open scoped Topology

/-- The EXISTING actual plus-bank hatted incidence at fixed geometry. -/
noncomputable def family (ell : ℕ) (hell : 2≤ell) (a R : ℝ) : ℂ → ℂ :=
  PhysicalIncidenceProjector.hatA .axial ell hell a R 1

theorem family_analytic (ell : ℕ) (hell : 2≤ell) {a R : ℝ}
    (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R) :
    AnalyticOnNhd ℂ (family ell hell a R) (closedBall (-(R:ℂ)) a) :=
  PhysicalIncidenceProjector.hatA_analytic_disk .axial ell hell ha hR (Or.inl rfl)

theorem factor_analytic (s : ℂ) : AnalyticAt ℂ PhysicalIncidenceProjector.factor s := by
  unfold PhysicalIncidenceProjector.factor
  fun_prop

/-- Normalizer clearance is a norm inequality, not just a formal factor
cancellation. The actual disk geometry later supplies its premise. -/
theorem factor_lower_of_exp_norm {s : ℂ}
    (hs : ‖Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s)‖≤(2/3:ℝ)) :
    (1/3:ℝ)≤‖PhysicalIncidenceProjector.factor s‖ := by
  have he : (1-Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s))+
      Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s)=1 := by ring
  have ht := norm_add_le (1-Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s))
    (Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s))
  rw [he,norm_one] at ht
  change (1/3:ℝ)≤‖1-Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s)‖
  linarith

/-- An actual local identity, with genuine plus bank and nonresonance
discharged at every nearby point. e1/projector normalization is unchanged. -/
theorem family_eq_factor_incidence_eventually
    (ell : ℕ) (hell : 2≤ell) {a R : ℝ}
    (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈ball (-(R:ℂ)) a)
    (hb : s∈ExteriorJost.rayDampingDomain 1) :
    family ell hell a R =ᶠ[𝓝 s]
      (fun z => PhysicalIncidenceProjector.factor z*PhysicalIncidence.Ainc .axial ell hell 1 z) := by
  have hop : IsOpen (ball (-(R:ℂ)) a∩ExteriorJost.rayDampingDomain 1) :=
    isOpen_ball.inter (ExteriorJost.ray_damping_domain_open 1)
  filter_upwards [hop.mem_nhds (show s∈ball (-(R:ℂ)) a∩ExteriorJost.rayDampingDomain 1 from ⟨hs,hb⟩)] with z hz
  exact PhysicalIncidenceProjector.hatA_ordinary_overlap .axial ell hell ha hR (Or.inl rfl)
    (ball_subset_closedBall hz.1) (full_kernel_bank_nonresonant hz.2) hz.2.le

end RWZ.PhysicalQNMZeros
