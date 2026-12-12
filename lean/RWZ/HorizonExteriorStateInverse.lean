import RWZ.HorizonExteriorGluing

/-! The actual, sheet-selected inverse on the WHOLE open horizontal strip.
At the axis this uses the closed root. All three pieces are identified
with genuine local inverse germs; periodicity of exp is not an identification
principle. Physical state selection is a separate later stage. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

def horizonExteriorStateStrip : Set ℂ := {X | X.im∈Ioo (-Real.pi) Real.pi}

theorem horizon_exterior_state_strip_open : IsOpen horizonExteriorStateStrip :=
  isOpen_Ioo.preimage Complex.continuous_im

noncomputable def horizonExteriorStateRho (X : ℂ) : ℂ :=
  if X.re<0 then physicalComplexRho (-Complex.exp X)
  else if 0<X.re then exteriorComplexRho X
  else horizonExteriorAxisRho X.im

theorem horizon_exterior_state_rho_left {X : ℂ} (hX : X.re<0) :
    horizonExteriorStateRho X=physicalComplexRho (-Complex.exp X) := by
  simp only [horizonExteriorStateRho,if_pos hX]

theorem horizon_exterior_state_rho_right {X : ℂ} (hX : 0<X.re) :
    horizonExteriorStateRho X=exteriorComplexRho X := by
  simp only [horizonExteriorStateRho,if_neg (not_lt.mpr hX.le),if_pos hX]

theorem horizon_exterior_state_rho_axis {X : ℂ} (hX : X.re=0) :
    horizonExteriorStateRho X=horizonExteriorAxisRho X.im := by
  simp [horizonExteriorStateRho,hX]

/-- Identification at ANY axis point of a germ, using its actual Log
inverse identity AND its norm-selected Lambert root. -/
theorem horizon_exterior_state_axis_identification {X ρ : ℂ} (hX : X.re=0)
    (hs : ρ-1∈Complex.slitPlane) (hn : ‖1-ρ‖≤1)
    (he : exteriorComplexTortoise ρ=X) : ρ=horizonExteriorAxisRho X.im := by
  have hXi : X=(X.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hX]
  have hz : ‖-Complex.exp X‖≤1 := by simp [Complex.norm_exp,hX]
  have hex := congrArg Complex.exp he
  rw [exteriorComplexTortoise,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hs)] at hex
  have hf : lambertForward (1-ρ)=-Complex.exp X := by
    unfold lambertForward
    simp only [sub_sub_cancel]
    calc
      _ = -(Complex.exp ρ*(ρ-1)) := by ring
      _ = _ := congrArg Neg.neg hex
  have hc := closed_lambert_spec (-Complex.exp X) hz
  have hu := lambert_closed_root_unique hz hn hc.1 (lambert_root_of_forward hf) hc.2
  change ρ=1-closedLambertT (horizonExteriorAxisSource X.im)
  rw [horizonExteriorAxisSource,←hXi,←hu]
  ring

/-- The pre-existing inverse-function germ agrees with the actual piecewise
inverse also at its OTHER imaginary-axis points. -/
theorem horizon_exterior_state_rho_germ {y : ℝ} (hy : y∈Ioo (-Real.pi) Real.pi) :
    ∃ (r : ℝ) (g : ℂ → ℂ), 0<r ∧
      AnalyticOnNhd ℂ g (Metric.ball ((y:ℂ)*Complex.I) r) ∧
      (∀ X∈Metric.ball ((y:ℂ)*Complex.I) r, horizonExteriorStateRho X=g X) ∧
      (∀ X∈Metric.ball ((y:ℂ)*Complex.I) r,
        X∈horizonExteriorStateStrip ∧ 0<(g X).re ∧
        g X-1∈Complex.slitPlane ∧ exteriorComplexTortoise (g X)=X) := by
  obtain ⟨r,g,hr,hg,hg0,hspec⟩ := horizon_exterior_axis_germ_exists hy
  refine ⟨r,g,hr,hg,?_,?_⟩
  · intro X hX
    have h := hspec X hX
    rcases lt_trichotomy X.re 0 with hl|he|hr
    · rw [horizon_exterior_state_rho_left hl]
      exact (h.2.2.2.2.2.1 hl).symm
    · rw [horizon_exterior_state_rho_axis he]
      exact (horizon_exterior_state_axis_identification he h.2.2.2.1
        h.2.2.1.le h.2.2.2.2.1).symm
    · rw [horizon_exterior_state_rho_right hr]
      exact (h.2.2.2.2.2.2 hr).symm
  · intro X hX
    have h := hspec X hX
    exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem horizon_exterior_state_rho_analytic :
    AnalyticOnNhd ℂ horizonExteriorStateRho horizonExteriorStateStrip := by
  intro X hX
  rcases lt_trichotomy X.re 0 with hl|he|hr
  · have hz : -Complex.exp X∈Metric.ball (0:ℂ) 1 := by
      simpa only [Metric.mem_ball,dist_zero_right,norm_neg,Complex.norm_exp]
        using Real.exp_lt_one_iff.mpr hl
    have hh : AnalyticAt ℂ (fun Y : ℂ => -Complex.exp Y) X := by fun_prop
    have ha := (physical_complex_rho_analytic _ hz).comp (f:=fun Y : ℂ => -Complex.exp Y) hh
    have hn : ∀ᶠ Y in 𝓝 X, Y.re<0 :=
      (Complex.continuous_re.continuousAt).eventually (eventually_lt_nhds hl)
    exact ha.congr (hn.mono (fun Y hY => (horizon_exterior_state_rho_left hY).symm))
  · obtain ⟨r,g,hpos,hg,hEq,hInv⟩ := horizon_exterior_state_rho_germ hX
    have hXi : X=(X.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [he]
    have hc : X∈Metric.ball ((X.im:ℂ)*Complex.I) r := by
      simpa only [←hXi] using (Metric.mem_ball_self (x:=X) hpos)
    have hn : ∀ᶠ Y in 𝓝 X, Y∈Metric.ball ((X.im:ℂ)*Complex.I) r := isOpen_ball.mem_nhds hc
    exact (hg X hc).congr (hn.mono (fun Y hY => (hEq Y hY).symm))
  · have hn : ∀ᶠ Y in 𝓝 X, 0<Y.re :=
      (Complex.continuous_re.continuousAt).eventually (eventually_gt_nhds hr)
    exact (exterior_complex_analytic X hr).congr
      (hn.mono (fun Y hY => (horizon_exterior_state_rho_right hY).symm))

end RWZ
