import RWZ.LowFrequencyAmplitudeBankSplitIntegral

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeRightDirectUpperArc (p : Parity) (ell : ℕ)
    (T X Y r : ℝ) : ℂ :=
  lowFrequencyAmplitudeOriginRightDirectArc p ell 1 T X Y 0 (Real.pi/2) r-
    lowFrequencyAmplitudeOriginRightDirectArc p ell (-1) T X Y 0 (Real.pi/2) r

noncomputable def lowFrequencyAmplitudeRightReflectedUpperArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) : ℂ :=
  lowFrequencyAmplitudeOriginRightReflectedArc p ell hell 1 T X Y 0 (Real.pi/2) r-
    lowFrequencyAmplitudeOriginRightReflectedArc p ell hell (-1) T X Y 0 (Real.pi/2) r

noncomputable def lowFrequencyAmplitudeRightDirectLowerArc (p : Parity) (ell : ℕ)
    (T X Y r : ℝ) : ℂ :=
  lowFrequencyAmplitudeOriginRightDirectArc p ell (-1) T X Y (Real.pi/2) Real.pi r-
    lowFrequencyAmplitudeOriginRightDirectArc p ell 1 T X Y (Real.pi/2) Real.pi r

noncomputable def lowFrequencyAmplitudeRightReflectedLowerArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) : ℂ :=
  lowFrequencyAmplitudeOriginRightReflectedArc p ell hell (-1) T X Y (Real.pi/2) Real.pi r-
    lowFrequencyAmplitudeOriginRightReflectedArc p ell hell 1 T X Y (Real.pi/2) Real.pi r

/-- Finite common indentation with the actual RIGHTbasis direct and
reflected pieces, both LEFTtoRIGHT orientations. Equality is proved before
the common radius tends to zero. No separate singular-term limit is taken. -/
theorem low_frequency_amplitude_actual_finite_common_indentation (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      lowFrequencyAmplitudeFullOriginUpperArc p ell hell T X Y r=
        lowFrequencyAmplitudeRightDirectUpperArc p ell T X Y r+
          lowFrequencyAmplitudeRightReflectedUpperArc p ell hell T X Y r ∧
      lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y r=
        lowFrequencyAmplitudeRightDirectLowerArc p ell T X Y r+
          lowFrequencyAmplitudeRightReflectedLowerArc p ell hell T X Y r) ∧
    Tendsto (fun r =>
      (lowFrequencyAmplitudeRightDirectUpperArc p ell T X Y r+
        lowFrequencyAmplitudeRightReflectedUpperArc p ell hell T X Y r)-
      (lowFrequencyAmplitudeRightDirectLowerArc p ell T X Y r+
        lowFrequencyAmplitudeRightReflectedLowerArc p ell hell T X Y r)) (𝓝[>] 0) (𝓝 0) := by
  have hquarter (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤Real.pi) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b r=
        lowFrequencyAmplitudeOriginRightDirectArc p ell σ T X Y a b r+
          lowFrequencyAmplitudeOriginRightReflectedArc p ell hell σ T X Y a b r := by
    obtain ⟨ε,hε,hεq,hc⟩ :=
      (low_frequency_amplitude_origin_actual_common_subdetour p ell hell hσ T X Y a b ha hab hb).1
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hrε
    exact (hc r hr hrε.le).2.2
  have ha : 0≤Real.pi/2 := (half_pos Real.pi_pos).le
  have hb : Real.pi/2≤Real.pi := by linarith [Real.pi_pos]
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0,
      lowFrequencyAmplitudeFullOriginUpperArc p ell hell T X Y r=
        lowFrequencyAmplitudeRightDirectUpperArc p ell T X Y r+
          lowFrequencyAmplitudeRightReflectedUpperArc p ell hell T X Y r ∧
      lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y r=
        lowFrequencyAmplitudeRightDirectLowerArc p ell T X Y r+
          lowFrequencyAmplitudeRightReflectedLowerArc p ell hell T X Y r := by
    filter_upwards [hquarter 1 (Or.inl rfl) 0 (Real.pi/2) le_rfl ha hb,
      hquarter (-1) (Or.inr rfl) 0 (Real.pi/2) le_rfl ha hb,
      hquarter 1 (Or.inl rfl) (Real.pi/2) Real.pi ha hb le_rfl,
      hquarter (-1) (Or.inr rfl) (Real.pi/2) Real.pi ha hb le_rfl] with r h1 h2 h3 h4
    dsimp [lowFrequencyAmplitudeFullOriginUpperArc,lowFrequencyAmplitudeRightDirectUpperArc,
      lowFrequencyAmplitudeRightReflectedUpperArc,lowFrequencyAmplitudeFullOriginLowerArc,
      lowFrequencyAmplitudeRightDirectLowerArc,lowFrequencyAmplitudeRightReflectedLowerArc]
    constructor
    · linear_combination h1-h2
    · linear_combination h4-h3
  refine ⟨he,?_⟩
  apply (low_frequency_amplitude_actual_full_origin_arcs p ell hell T X Y).2.2.2.congr'
  filter_upwards [he] with r hr
  rw [hr.1,hr.2]

end RWZ
