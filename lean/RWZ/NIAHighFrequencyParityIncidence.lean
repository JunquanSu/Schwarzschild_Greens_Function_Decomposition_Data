import RWZ.NIAHighFrequencyParitySource
import RWZ.RegularizedIncidenceParity

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

theorem hat_a_strict_parity (ell : ℕ) (hell : 2≤ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0<a)
    (hr : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    (hz : PhysicalIncidenceProjector.threshold .polar ell a≤R)
    (hσ : σ=1 ∨ σ= -1) (hs : s∈closedBall (-(R:ℂ)) a) (hd : s∈rayDampingDomain σ) :
    PhysicalIncidenceProjector.hatA .polar ell hell a R σ s=
      PhysicalIncidenceProjector.hatA .axial ell hell a R σ s := by
  rw [PhysicalIncidenceProjector.hatA_ordinary_overlap .polar ell hell ha hz hσ hs
      (full_kernel_bank_nonresonant hd) hd.le,
    PhysicalIncidenceProjector.hatA_ordinary_overlap .axial ell hell ha hr hσ hs
      (full_kernel_bank_nonresonant hd) hd.le,
    RegularizedIncidenceParity.actual_Ainc_strict_parity ell hell hσ hd]

/-- ACTUAL hatted incidence equality across the entire fixed disk. The
regularized families, not raw assigned horizon values, are extended. -/
theorem hat_a_parity_disk (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a)
    (hr : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    (hz : PhysicalIncidenceProjector.threshold .polar ell a≤R) :
    EqOn (PhysicalIncidenceProjector.hatA .polar ell hell a R 1)
      (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) (closedBall (-(R:ℂ)) a) := by
  have hZ := PhysicalIncidenceProjector.hatA_analytic_disk .polar ell hell ha hz (Or.inl rfl)
  have hR := PhysicalIncidenceProjector.hatA_analytic_disk .axial ell hell ha hr (Or.inl rfl)
  let z : ℂ := -(R:ℂ)-Complex.I*((a/2:ℝ):ℂ)
  have hzb : z∈ball (-(R:ℂ)) a := by
    rw [mem_ball,dist_eq_norm]
    have he : z-(-(R:ℂ))= -(Complex.I*((a/2:ℝ):ℂ)) := by dsimp [z];ring
    rw [he,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos ha)]
    linarith
  have hzi : z.im<0 := by dsimp [z];simp;linarith
  apply hZ.eqOn_of_preconnected_of_eventuallyEq hR (convex_closedBall _ _).isPreconnected
    (ball_subset_closedBall hzb)
  filter_upwards [isOpen_ball.mem_nhds hzb,
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hzi] with s hs hi
  have hd : s∈rayDampingDomain 1 := by
    simpa [rayDampingDomain,damping,speed,Complex.mul_re] using neg_pos.mpr hi
  exact hat_a_strict_parity ell hell ha hr hz (Or.inl rfl) (ball_subset_closedBall hs) hd

theorem actual_polar_denominator (ell : ℕ) (hell : 2≤ell) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν →
      ‖normalizedA .polar ell hell 1 ν (-(ν:ℂ))-modelWaveDenominator (2*Real.pi*ν)‖≤C/Real.sqrt ν ∧
      1/2≤‖normalizedA .polar ell hell 1 ν (-(ν:ℂ))‖ ∧
      PhysicalIncidenceProjector.hatA .polar ell hell 1 ν 1 (-(ν:ℂ))≠0 := by
  obtain ⟨νa,C,hνa,hC,hb⟩ := actual_rw_denominator ell hell
  let ν0 := max νa (max (PhysicalIncidenceProjector.threshold .axial ell 1)
    (PhysicalIncidenceProjector.threshold .polar ell 1))
  refine ⟨ν0,C,hνa.trans_le (le_max_left _ _),hC,?_⟩
  intro ν hν
  have hr : PhysicalIncidenceProjector.threshold .axial ell 1≤ν :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hz : PhysicalIncidenceProjector.threshold .polar ell 1≤ν :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have he := hat_a_parity_disk ell hell (by norm_num) hr hz
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  have hh := hb ν ((le_max_left _ _).trans hν)
  have hn : normalizedA .polar ell hell 1 ν (-(ν:ℂ))=normalizedA .axial ell hell 1 ν (-(ν:ℂ)) := by
    unfold normalizedA
    rw [he]
  rw [hn,he]
  exact hh

end RWZ.NIAHighFrequency
