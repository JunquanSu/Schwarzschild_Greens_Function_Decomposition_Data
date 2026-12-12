import RWZ.LowFrequencyAmplitudeBankArcIntegral

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Upper k half-circle, LEFT to RIGHT (clockwise): reverse the left
bank upper quarter, then traverse the right bank upper quarter. -/
noncomputable def lowFrequencyAmplitudeFullOriginUpperArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) : ℂ :=
  lowFrequencyAmplitudeBankArcIntegral p ell hell 1 T X Y 0 (Real.pi/2) r-
    lowFrequencyAmplitudeBankArcIntegral p ell hell (-1) T X Y 0 (Real.pi/2) r

/-- Lower k half-circle, LEFT to RIGHT (counterclockwise), with the
two actual NIA bank assignments retained at its bottom point. -/
noncomputable def lowFrequencyAmplitudeFullOriginLowerArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) : ℂ :=
  lowFrequencyAmplitudeBankArcIntegral p ell hell (-1) T X Y (Real.pi/2) Real.pi r-
    lowFrequencyAmplitudeBankArcIntegral p ell hell 1 T X Y (Real.pi/2) Real.pi r

/-- Physical-only full-origin facade. All four literal bank pieces are
genuinely Bochner integrable at sufficiently small common radius. Both
oriented half-circles and their common-indentation difference tend to zero.
This does not give a sharp cut density power or a shared frequency jet. -/
theorem low_frequency_amplitude_actual_full_origin_arcs (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      IntervalIntegrable (lowFrequencyAmplitudeBankArcDensity p ell hell 1 T X Y r) volume 0 Real.pi ∧
      IntervalIntegrable (lowFrequencyAmplitudeBankArcDensity p ell hell (-1) T X Y r) volume 0 Real.pi) ∧
    Tendsto (lowFrequencyAmplitudeFullOriginUpperArc p ell hell T X Y) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => lowFrequencyAmplitudeFullOriginUpperArc p ell hell T X Y r-
      lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y r) (𝓝[>] 0) (𝓝 0) := by
  have hhalf (σ : ℝ) (hσ : σ=1 ∨ σ= -1) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      IntervalIntegrable (lowFrequencyAmplitudeBankArcDensity p ell hell σ T X Y r) volume 0 Real.pi := by
    obtain ⟨ε,C,hε,hεq,hC,hbound⟩ :=
      (low_frequency_amplitude_bank_actual_origin_half_circle p ell hell hσ T X Y).1
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hrε
    exact (hbound r hr hrε.le).1
  have ha : 0≤Real.pi/2 := (half_pos Real.pi_pos).le
  have hb : Real.pi/2≤Real.pi := by linarith [Real.pi_pos]
  have hup := (low_frequency_amplitude_bank_actual_origin_subarc p ell hell (σ:=1) (Or.inl rfl)
    T X Y 0 (Real.pi/2) le_rfl ha hb).2.sub
      (low_frequency_amplitude_bank_actual_origin_subarc p ell hell (σ:= -1) (Or.inr rfl)
        T X Y 0 (Real.pi/2) le_rfl ha hb).2
  have hdown := (low_frequency_amplitude_bank_actual_origin_subarc p ell hell (σ:= -1) (Or.inr rfl)
    T X Y (Real.pi/2) Real.pi ha hb le_rfl).2.sub
      (low_frequency_amplitude_bank_actual_origin_subarc p ell hell (σ:=1) (Or.inl rfl)
        T X Y (Real.pi/2) Real.pi ha hb le_rfl).2
  simp only [sub_zero] at hup hdown
  exact ⟨(hhalf 1 (Or.inl rfl)).and (hhalf (-1) (Or.inr rfl)),hup,hdown,
    by simpa only [sub_zero] using hup.sub hdown⟩

end RWZ
