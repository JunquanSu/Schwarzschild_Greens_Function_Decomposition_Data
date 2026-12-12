import RWZ.LowFrequencyAmplitudeBankArcWindow

namespace RWZ
open Set Filter ExteriorJost ASFrequencyIndentation MeasureTheory
open scoped Topology

/-- Literal k=i*s contour density, including dk=i*ds and e^(-ikT)=e^(sT).
The bank sigma is fixed on its own half-circle, endpoints included. -/
noncomputable def lowFrequencyAmplitudeBankArcDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y r θ : ℝ) : ℂ :=
  Complex.exp (radial σ r θ*(T:ℂ))*ContinuedUP.green p ell hell σ (radial σ r θ) X Y*
    (Complex.I*tangent σ r θ)

/-- Genuine continuity and a common C*r bound on every angle of the
actual bank half-circle. Both epsilon and C are derived physical outputs. -/
theorem low_frequency_amplitude_bank_actual_arc_control (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    ∃ ε C : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ 0<C ∧ ∀ r : ℝ, 0<r → r≤ε →
      ContinuousOn (lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r) (Icc 0 Real.pi) ∧
        ∀ θ∈Icc 0 Real.pi, ‖lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r θ‖≤C*r := by
  obtain ⟨ε,hε,hεq,hw⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell hσ X Y
  let H := ‖staticInfinityGreen p ell hell X Y‖+1
  let C := Real.exp (|T| *ε)*H
  have hH : 0<H := by dsimp [H]; positivity
  refine ⟨ε,C,hε,hεq,mul_pos (Real.exp_pos _) hH,fun r hr hrε => ?_⟩
  let D := {z : ℂ | z∈closedRayDamping σ ∧ ‖z‖≤ε}
  have hg : ContinuousOn (fun z => ContinuedUP.green p ell hell σ z X Y) D := by
    intro z hz
    have hwin := hw z hz.1.2 hz.2 hz.1.1
    exact (low_frequency_amplitude_bank_green_continuousWithinAt p ell hell hσ X Y hz.1
      (hz.2.trans_lt hεq) hwin.1).mono (fun _ hz => hz.1)
  have hp : Continuous (radial σ r) := by unfold radial; fun_prop
  have hm : MapsTo (radial σ r) (Icc 0 Real.pi) D := by
    intro θ hθ
    exact ⟨low_frequency_amplitude_bank_arc_closed hσ hr hθ,by simpa only [radial_norm,abs_of_pos hr] using hrε⟩
  have hgr := hg.comp hp.continuousOn hm
  have he : Continuous (fun θ : ℝ => Complex.exp (radial σ r θ*(T:ℂ))) := by dsimp [radial]; fun_prop
  have ht : Continuous (fun θ : ℝ => Complex.I*tangent σ r θ) := by dsimp [tangent,radial]; fun_prop
  refine ⟨(he.continuousOn.mul hgr).mul ht.continuousOn,?_⟩
  intro θ hθ
  have hclosed := low_frequency_amplitude_bank_arc_closed hσ hr hθ
  have hn : ‖radial σ r θ‖=r := by rw [radial_norm,abs_of_pos hr]
  have hb := (hw (radial σ r θ) hclosed.2 (by rwa [hn]) hclosed.1).2
  have hexp : ‖Complex.exp (radial σ r θ*(T:ℂ))‖≤Real.exp (|T| *ε) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ‖radial σ r θ*(T:ℂ)‖ := Complex.re_le_norm _
      _ = r*|T| := by rw [norm_mul,hn,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ ε*|T| := mul_le_mul_of_nonneg_right hrε (abs_nonneg _)
      _ = |T| *ε := mul_comm _ _
  have htan : ‖Complex.I*tangent σ r θ‖=r := by
    rw [norm_mul,Complex.norm_I,one_mul,tangent,norm_mul,tangent_multiplier_norm hσ,one_mul,hn]
  rw [lowFrequencyAmplitudeBankArcDensity,norm_mul,norm_mul,htan]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hexp hb (norm_nonneg _) (Real.exp_pos _).le) hr.le

end RWZ
