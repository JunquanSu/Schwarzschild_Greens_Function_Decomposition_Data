import RWZ.HorizonExteriorGluingLocal

/-! Separate identification with the actual left horizon root and the
actual right nonperiodic principal-Log exterior inverse. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_left_identification {X ρ : ℂ} (hX : X.re<0)
    (hs : ρ-1∈Complex.slitPlane) (hn : ‖1-ρ‖≤1)
    (he : exteriorComplexTortoise ρ=X) :
    ρ=physicalComplexRho (-Complex.exp X) := by
  have hz : ‖-Complex.exp X‖<1 := by
    rw [norm_neg,Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hX
  have hex := congrArg Complex.exp he
  rw [exteriorComplexTortoise,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hs)] at hex
  have hf : lambertForward (1-ρ)=-Complex.exp X := by
    unfold lambertForward
    simp only [sub_sub_cancel]
    calc
      _ = -(Complex.exp ρ*(ρ-1)) := by ring
      _ = _ := congrArg Neg.neg hex
  have ht := physical_lambert_unique (-Complex.exp X) (1-ρ) hz hn (lambert_root_of_forward hf)
  unfold physicalComplexRho
  linear_combination -ht

/-- Open-ball inverse-function germ through the ACTUAL closed boundary root.
Both side identifications, positive rho and the original strip are derived.
No physical entry germ or desired gluing identity is a caller premise. -/
theorem horizon_exterior_axis_germ_exists {y : ℝ} (hy : y∈Ioo (-Real.pi) Real.pi) :
    ∃ (r : ℝ) (g : ℂ → ℂ), 0<r ∧
      AnalyticOnNhd ℂ g (Metric.ball ((y:ℂ)*Complex.I) r) ∧
      g ((y:ℂ)*Complex.I)=horizonExteriorAxisRho y ∧
      ∀ X∈Metric.ball ((y:ℂ)*Complex.I) r,
        X.im∈Ioo (-Real.pi) Real.pi ∧
        0<(g X).re ∧ ‖1-g X‖<1 ∧ g X-1∈Complex.slitPlane ∧
        exteriorComplexTortoise (g X)=X ∧
        (X.re<0 → g X=physicalComplexRho (-Complex.exp X)) ∧
        (0<X.re → g X=exteriorComplexRho X) := by
  let X0 : ℂ := (y:ℂ)*Complex.I
  let ρ := horizonExteriorAxisRho y
  have hs : ρ-1∈Complex.slitPlane := horizon_exterior_axis_radial_slit hy
  have hF : exteriorComplexTortoise ρ=X0 := horizon_exterior_axis_log_inverse hy
  obtain ⟨r0,g,hr0,hgA,hg0,hgInv⟩ := horizon_exterior_local_analytic_inverse hs
  rw [hF] at hgA hg0 hgInv
  have hcenter : X0∈Metric.ball X0 r0 := Metric.mem_ball_self hr0
  have hgc : ContinuousAt g X0 := (hgA X0 hcenter).continuousAt
  have hn0 : ‖1-g X0‖<1 := by
    rw [hg0]
    have hc := closed_lambert_spec (horizonExteriorAxisSource y) (horizon_exterior_axis_source_norm y).le
    have hh := lambert_closed_root_strict (horizon_exterior_axis_source_norm y).le
      (horizon_exterior_axis_source_not_critical hy) hc.1 hc.2
    simpa [ρ,horizonExteriorAxisRho,closedComplexRho] using hh
  have hp0 : 0<(g X0).re := by rw [hg0]; exact horizon_exterior_axis_rho_positive hy
  have hn : ∀ᶠ X in 𝓝 X0, ‖1-g X‖<1 :=
    ((continuousAt_const.sub hgc).norm).eventually (eventually_lt_nhds hn0)
  have hp : ∀ᶠ X in 𝓝 X0, 0<(g X).re :=
    (Complex.continuous_re.continuousAt.comp hgc).eventually (eventually_gt_nhds hp0)
  have hi : ∀ᶠ X in 𝓝 X0, X.im∈Ioo (-Real.pi) Real.pi :=
    (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds (by simpa [X0] using hy)
  have hall : ∀ᶠ X in 𝓝 X0, X∈Metric.ball X0 r0 ∧
      X.im∈Ioo (-Real.pi) Real.pi ∧ 0<(g X).re ∧ ‖1-g X‖<1 := by
    filter_upwards [isOpen_ball.mem_nhds hcenter,hi,hp,hn] with X hX hXi hXp hXn
    exact ⟨hX,hXi,hXp,hXn⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨r,g,hr,?_,hg0,?_⟩
  · exact hgA.mono (fun X hX => (hball hX).1)
  · intro X hX
    have hh := hball hX
    have hInv := hgInv X hh.1
    refine ⟨hh.2.1,hh.2.2.1,hh.2.2.2,hInv.1,hInv.2,?_,?_⟩
    · intro hleft
      exact horizon_exterior_left_identification hleft hInv.1 hh.2.2.2.le hInv.2
    · intro hright
      exact exterior_complex_unique X (g X) hright hInv.1 hInv.2

end RWZ
