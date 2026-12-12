import RWZ.LowFrequencyAmplitudeBankSplitConnection
import RWZ.LowFrequencyAmplitudeBankArc

namespace RWZ
open Set Filter ExteriorJost ASFrequencyIndentation MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeOriginRightDirectDensity (p : Parity) (ell : ℕ)
    (σ T X Y r θ : ℝ) : ℂ :=
  Complex.exp (radial σ r θ*(T:ℂ))*lowFrequencyAmplitudeOriginRightDirect p ell σ (radial σ r θ) X Y*
    (Complex.I*tangent σ r θ)

noncomputable def lowFrequencyAmplitudeOriginRightReflectedDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y r θ : ℝ) : ℂ :=
  Complex.exp (radial σ r θ*(T:ℂ))*lowFrequencyAmplitudeOriginRightReflected p ell hell σ (radial σ r θ) X Y*
    (Complex.I*tangent σ r θ)

theorem low_frequency_amplitude_origin_right_direct_density_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ r : ℝ} (hσ : σ=1 ∨ σ= -1) (hr : 0<r) (T X Y : ℝ) :
    ContinuousOn (lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r) (Icc 0 Real.pi) := by
  have hp : Continuous (radial σ r) := by unfold radial; fun_prop
  have hm (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) : radial σ r θ∈closedRayDamping σ :=
    low_frequency_amplitude_bank_arc_closed hσ hr hθ
  have hn (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) : -radial σ r θ∈closedRayDamping (-σ) := by
    have hs := hm θ hθ
    exact ⟨by rw [RightJost.opposite_damping]; exact hs.1,neg_ne_zero.mpr hs.2⟩
  have hu := ((ContinuedUP.state_closed_continuous p ell hell hσ (max X Y)).fst).comp hp.continuousOn hm
  have hd := ((ContinuedUP.state_closed_continuous p ell hell (RightJost.opposite_direction hσ) (min X Y)).fst).comp
    hp.neg.continuousOn hn
  have hden : Continuous (fun θ : ℝ => -2*radial σ r θ) := continuous_const.mul hp
  have hden0 (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) : (-2:ℂ)*radial σ r θ≠0 :=
    mul_ne_zero (by norm_num) (hm θ hθ).2
  have hg := (hd.mul hu).div hden.continuousOn hden0
  have he : Continuous (fun θ : ℝ => Complex.exp (radial σ r θ*(T:ℂ))) := by unfold radial; fun_prop
  have ht : Continuous (fun θ : ℝ => Complex.I*tangent σ r θ) := by unfold tangent radial; fun_prop
  exact (he.continuousOn.mul hg).mul ht.continuousOn

/-- At every sufficiently small COMMON radius the actual direct and
reflected densities are individually continuous on the closed angular
interval, and their literal sum is the SAME full Green density. -/
theorem low_frequency_amplitude_origin_actual_finite_split_density (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    ∃ ε : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ ∀ r : ℝ, 0<r → r≤ε →
      ContinuousOn (lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r) (Icc 0 Real.pi) ∧
      ContinuousOn (lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r) (Icc 0 Real.pi) ∧
      ∀ θ∈Icc 0 Real.pi, lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r θ=
        lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r θ+
          lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r θ := by
  obtain ⟨ε1,hε1,hε1q,hw⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell hσ X Y
  obtain ⟨ε2,C,hε2,hε2q,hC,hcontrol⟩ := low_frequency_amplitude_bank_actual_arc_control p ell hell hσ T X Y
  refine ⟨min ε1 ε2,lt_min hε1 hε2,(min_le_left _ _).trans_lt hε1q,fun r hr hrε => ?_⟩
  have hd := low_frequency_amplitude_origin_right_direct_density_continuous p ell hell hσ hr T X Y
  have hf := (hcontrol r hr (hrε.trans (min_le_right _ _))).1
  have he (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) : lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r θ=
      lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r θ+
        lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r θ := by
    have hs := low_frequency_amplitude_bank_arc_closed hσ hr hθ
    have hr1 : r≤ε1 := hrε.trans (min_le_left _ _)
    have hnorm : ‖radial σ r θ‖≤ε1 := by simpa only [radial_norm,abs_of_pos hr] using hr1
    have hW := (hw (radial σ r θ) hs.2 hnorm hs.1).1
    have hsplit := low_frequency_amplitude_origin_actual_right_split p ell hell hσ hs.2 hs.1 hW X Y
    dsimp [lowFrequencyAmplitudeBankArcDensity,lowFrequencyAmplitudeOriginRightDirectDensity,
      lowFrequencyAmplitudeOriginRightReflectedDensity]
    rw [hsplit]
    ring
  refine ⟨hd,?_,he⟩
  apply (hf.sub hd).congr
  intro θ hθ
  linear_combination -(he θ hθ)

end RWZ
