import RWZ.HorizonRadialCompanionLogs

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

noncomputable def value (L : ℝ) (s : ℂ) (logBranch : ℂ→ℂ) (q : ℂ) : ℂ :=
  Complex.exp (s*logBranch q)*gaugeValue L s q
noncomputable def first (L : ℝ) (s : ℂ) (logBranch : ℂ→ℂ) (q : ℂ) : ℂ :=
  Complex.exp (s*logBranch q)*gaugeFirst L s q

private theorem exponential_factor (s : ℂ) (logBranch : ℂ→ℂ) (q : ℂ) :
    Complex.exp (s*coordinate logBranch q)=Complex.exp (s*logBranch q)*Complex.exp (s*(1+q)) := by
  rw [show s*coordinate logBranch q=s*logBranch q+s*(1+q) by unfold coordinate;ring,Complex.exp_add]

theorem actual_series_value (L : ℝ) (s : ℂ) {logBranch : ℂ→ℂ} {q : ℂ}
    (he : Complex.exp (logBranch q)=q) :
    value L s logBranch q=physicalFrobeniusHorizon (physicalRWCoeff L) s (coordinate logBranch q) := by
  unfold value gaugeValue physicalFrobeniusHorizon
  rw [actual_argument_coordinate he,exponential_factor]
  ring

theorem actual_series_first (L : ℝ) (s : ℂ) {logBranch : ℂ→ℂ} {q : ℂ}
    (he : Complex.exp (logBranch q)=q) :
    first L s logBranch q=physicalFrobeniusHorizonState (physicalRWCoeff L) s (coordinate logBranch q) := by
  unfold first gaugeFirst physicalFrobeniusHorizonState
  rw [actual_argument_coordinate he,exponential_factor]
  ring

/-- The true ordinary radial two-row equations, only used as a conclusion. -/
def StateFacts (L : ℝ) (s : ℂ) (logBranch : ℂ→ℂ) (q : ℂ) : Prop :=
  HasDerivAt (value L s logBranch) (((1+q)/q)*first L s logBranch q) q ∧
  HasDerivAt (first L s logBranch)
    (((1+q)/q)*(s^2+complexRWPotential L (1+q))*value L s logBranch q) q

private theorem branch_system (L : ℝ) (s : ℂ) (hs : HorizonNonresonant s)
    {logBranch : ℂ→ℂ} {q : ℂ} (hq : ‖q‖<radius) (h0 : q≠0)
    (hl : HasDerivAt logBranch q⁻¹ q) (he : Complex.exp (logBranch q)=q)
    (hne : ∀ᶠu : ℂ in 𝓝 q,Complex.exp (logBranch u)=u) : StateFacts L s logBranch q := by
  have hw0 : physicalComplexRW L 0=0 := by
    simp [physicalComplexRW,physicalComplexRho,physical_lambert_zero,complexRWPotential]
  have hsys := horizon_floquet_analytic_system (physical_complex_rw_analytic L) hw0 s
    (coordinate logBranch q) hs (coordinate_real_negative hq he)
  have hc : physicalTaylorCoeff (physicalComplexRW L)=physicalRWCoeff L := rfl
  rw [hc] at hsys
  have hX := coordinate_hasDeriv h0 hl
  have hv : value L s logBranch =ᶠ[𝓝 q]
      (fun u=>physicalFrobeniusHorizon (physicalRWCoeff L) s (coordinate logBranch u)) := by
    filter_upwards [hne] with u hu
    exact actual_series_value L s hu
  have hf : first L s logBranch =ᶠ[𝓝 q]
      (fun u=>physicalFrobeniusHorizonState (physicalRWCoeff L) s (coordinate logBranch u)) := by
    filter_upwards [hne] with u hu
    exact actual_series_first L s hu
  constructor
  · have hd := (hsys.1.comp q hX).congr_of_eventuallyEq hv
    apply hd.congr_deriv
    rw [←actual_series_first L s he]
    ring
  · have hd := (hsys.2.comp q hX).congr_of_eventuallyEq hf
    apply hd.congr_deriv
    rw [actual_argument_coordinate he,actual_RW_radial_source L hq,←actual_series_value L s he]
    ring

/-- Actual physical positive-lattice horizon states on all three explicit
local logarithm branches. Every logarithm/ODE/source premise is discharged. -/
theorem actual_lattice_three_branch_systems (L : ℝ) {N : ℕ} (hN : 0<N)
    {q : ℂ} (hq : ‖q‖<radius) :
    (q∈Complex.slitPlane→StateFacts L ((N:ℂ)/2) Complex.log q) ∧
    (-q∈Complex.slitPlane→StateFacts L ((N:ℂ)/2) upperLog q ∧
      StateFacts L ((N:ℂ)/2) lowerLog q) := by
  have hs := positive_lattice_nonresonant hN
  constructor
  · intro hslit
    have he := Complex.exp_log (Complex.slitPlane_ne_zero hslit)
    have hn : ∀ᶠu : ℂ in 𝓝 q,Complex.exp (Complex.log u)=u := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hslit] with u hu
      exact Complex.exp_log (Complex.slitPlane_ne_zero hu)
    exact branch_system L _ hs hq (Complex.slitPlane_ne_zero hslit) (Complex.hasDerivAt_log hslit) he hn
  · intro hslit
    have hd : IsOpen {u : ℂ | -u∈Complex.slitPlane} := Complex.isOpen_slitPlane.preimage continuous_neg
    have h0 : q≠0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hslit)
    constructor
    · apply branch_system L _ hs hq h0 (upper_log_hasDeriv hslit) (upper_log_exp hslit)
      filter_upwards [hd.mem_nhds hslit] with u hu
      exact upper_log_exp hu
    · apply branch_system L _ hs hq h0 (lower_log_hasDeriv hslit) (lower_log_exp hslit)
      filter_upwards [hd.mem_nhds hslit] with u hu
      exact lower_log_exp hu

end RWZ.HorizonRadialCompanion
