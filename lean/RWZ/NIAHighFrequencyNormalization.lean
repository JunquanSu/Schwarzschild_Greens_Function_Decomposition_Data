import RWZ.NIAHighFrequencyQuotient

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

noncomputable def normalizingPhase (s : ℂ) : ℂ := horizonFloquetMultiplier s/(2*Complex.I)

theorem normalizing_phase_nonzero (s : ℂ) : normalizingPhase s≠0 :=
  div_ne_zero (PhysicalIncidenceProjector.multiplier_nonzero s)
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)

theorem real_multiplier (ν : ℝ) :
    horizonFloquetMultiplier (ν:ℂ)=(Real.cos (2*Real.pi*ν):ℂ)+
      (Real.sin (2*Real.pi*ν):ℂ)*Complex.I := by
  unfold horizonFloquetMultiplier
  rw [show 2*(Real.pi:ℂ)*Complex.I*(ν:ℂ)=((2*Real.pi*ν:ℝ):ℂ)*Complex.I by push_cast;ring]
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem negative_real_multiplier (ν : ℝ) :
    horizonFloquetMultiplier (-(ν:ℂ))=(Real.cos (2*Real.pi*ν):ℂ)-
      (Real.sin (2*Real.pi*ν):ℂ)*Complex.I := by
  rw [←Complex.ofReal_neg,real_multiplier]
  simp only [mul_neg,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem real_multiplier_norm (ν : ℝ) : ‖horizonFloquetMultiplier (ν:ℂ)‖=1 := by
  unfold horizonFloquetMultiplier
  rw [show 2*(Real.pi:ℂ)*Complex.I*(ν:ℂ)=((2*Real.pi*ν:ℝ):ℂ)*Complex.I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem normalizing_phase_norm (ν : ℝ) : ‖normalizingPhase (-(ν:ℂ))‖=1/2 := by
  unfold normalizingPhase
  rw [norm_div,←Complex.ofReal_neg,real_multiplier_norm]
  norm_num [norm_mul]

/-- Paper's REAL-axis normalization: phi*ProjectorHatH=-sin(theta)*H.
The equality is exact and includes the regularizer's zeros. -/
theorem normalizing_phase_factor (ν : ℝ) :
    normalizingPhase (-(ν:ℂ))*PhysicalIncidenceProjector.factor (-(ν:ℂ))=
      (-(Real.sin (2*Real.pi*ν)):ℂ) := by
  have hm := PhysicalIncidenceProjector.multiplier_nonzero (-(ν:ℂ))
  rw [←PhysicalIncidenceProjector.factor_ratio,PhysicalIncidenceProjector.multiplier_neg]
  unfold normalizingPhase
  have he : (horizonFloquetMultiplier (-(ν:ℂ)))⁻¹=horizonFloquetMultiplier (ν:ℂ) := by
    simpa only [neg_neg] using (PhysicalIncidenceProjector.multiplier_neg (-(ν:ℂ))).symm
  calc
    _ = (horizonFloquetMultiplier (-(ν:ℂ))-(horizonFloquetMultiplier (-(ν:ℂ)))⁻¹)/(2*Complex.I) := by
      field_simp [hm,Complex.I_ne_zero]
      ring
    _ = _ := by
      rw [he,negative_real_multiplier,real_multiplier]
      field_simp [Complex.I_ne_zero]
      ring_nf

theorem normalizing_phase_incidence_model (ν : ℝ) :
    normalizingPhase (-(ν:ℂ))*(1+3*(horizonFloquetMultiplier (-(ν:ℂ)))⁻¹^2)=
      modelWaveDenominator (2*Real.pi*ν) := by
  have hm := PhysicalIncidenceProjector.multiplier_nonzero (-(ν:ℂ))
  have he : (horizonFloquetMultiplier (-(ν:ℂ)))⁻¹=horizonFloquetMultiplier (ν:ℂ) := by
    simpa only [neg_neg] using (PhysicalIncidenceProjector.multiplier_neg (-(ν:ℂ))).symm
  unfold normalizingPhase modelWaveDenominator
  calc
    _ = (horizonFloquetMultiplier (-(ν:ℂ))+3*(horizonFloquetMultiplier (-(ν:ℂ)))⁻¹)/(2*Complex.I) := by
      field_simp [hm,Complex.I_ne_zero]
      ring
    _ = _ := by
      rw [he,negative_real_multiplier,real_multiplier]
      field_simp [Complex.I_ne_zero]
      ring_nf
      simp only [Complex.I_sq]
      ring

theorem normalizing_phase_positive_model (s : ℂ) :
    normalizingPhase s*(2*Complex.I/horizonFloquetMultiplier s)=1 := by
  unfold normalizingPhase
  field_simp [PhysicalIncidenceProjector.multiplier_nonzero s,Complex.I_ne_zero]

noncomputable def normalizedH (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (R X : ℝ) (s : ℂ) : ℂ :=
  normalizingPhase s*(PhysicalIncidenceProjector.hatState p ell hell R X s).1

noncomputable def normalizedA (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (a R : ℝ) (s : ℂ) : ℂ :=
  normalizingPhase s*PhysicalIncidenceProjector.hatA p ell hell a R 1 s

theorem normalized_density_eq (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (a R ν X Y : ℝ) :
    gapDensity (niaStrengthReal p ell ν) ν
      (normalizedH p ell hell R X (-(ν:ℂ))) (normalizedH p ell hell R Y (-(ν:ℂ)))
      (normalizedA p ell hell a R (-(ν:ℂ)))=regularDensity p ell hell a R ν X Y :=
  gap_density_gauge (normalizing_phase_nonzero _) _ _ _ _ _

end RWZ.NIAHighFrequency
