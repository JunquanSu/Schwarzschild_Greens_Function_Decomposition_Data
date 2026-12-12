import RWZ.LowFrequencyAmplitudeBankArcDensity

namespace RWZ
open Set Filter ExteriorJost ASFrequencyIndentation MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeBankArcIntegral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y a b r : ℝ) : ℂ :=
  ∫ θ in a..b, lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r θ

/-- Literal ordinary k-contour subarcs, including genuine Bochner
integrability, derived O(r) norm and limit zero. The hypothesis only places
the requested angular endpoints inside a physical bank half-circle. -/
theorem low_frequency_amplitude_bank_actual_origin_subarc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y a b : ℝ)
    (ha : 0≤a) (hab : a≤b) (hb : b≤Real.pi) :
    (∃ ε C : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ 0<C ∧ ∀ r : ℝ, 0<r → r≤ε →
      IntervalIntegrable (lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r) volume a b ∧
        ‖lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b r‖≤C*r) ∧
      Tendsto (lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,C,hε,hεq,hC,hcontrol⟩ := low_frequency_amplitude_bank_actual_arc_control p ell hell hσ T X Y
  have hbound (r : ℝ) (hr : 0<r) (hrε : r≤ε) :
      IntervalIntegrable (lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r) volume a b ∧
        ‖lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b r‖≤(C*Real.pi)*r := by
    have hc := hcontrol r hr hrε
    have hsub : Icc a b ⊆ Icc 0 Real.pi := fun _ hθ => ⟨ha.trans hθ.1,hθ.2.trans hb⟩
    refine ⟨(hc.1.mono hsub).intervalIntegrable_of_Icc hab,?_⟩
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r) (C:=C*r) (by
        intro θ hθ
        rw [uIoc_of_le hab] at hθ
        exact hc.2 θ (hsub ⟨hθ.1.le,hθ.2⟩))
    change ‖lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b r‖≤_
    calc
      _ ≤ C*r*|b-a| := hn
      _ = C*r*(b-a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ C*r*Real.pi := mul_le_mul_of_nonneg_left (by linarith) (mul_pos hC hr).le
      _ = (C*Real.pi)*r := by ring
  refine ⟨⟨ε,C*Real.pi,hε,hεq,mul_pos hC Real.pi_pos,hbound⟩,?_⟩
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b r‖≤(C*Real.pi)*r := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hrε
    exact (hbound r hr hrε.le).2
  have hz : Tendsto (fun r : ℝ => (C*Real.pi)*r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_id.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).const_mul (C*Real.pi)
  exact squeeze_zero_norm' he hz

/-- BOTH actual bank half-circles around k=0 have zero contribution.
All time/source/observer inputs remain arbitrary physical inputs. This is
proved from whole-angle matching and continuity, not NIA axial boundedness. -/
theorem low_frequency_amplitude_bank_actual_origin_half_circle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    (∃ ε C : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ 0<C ∧ ∀ r : ℝ, 0<r → r≤ε →
      IntervalIntegrable (lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r) volume 0 Real.pi ∧
        ‖lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y 0 Real.pi r‖≤C*r) ∧
      Tendsto (lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y 0 Real.pi) (𝓝[>] 0) (𝓝 0) :=
  low_frequency_amplitude_bank_actual_origin_subarc p ell hell hσ T X Y 0 Real.pi
    le_rfl Real.pi_pos.le le_rfl

end RWZ
