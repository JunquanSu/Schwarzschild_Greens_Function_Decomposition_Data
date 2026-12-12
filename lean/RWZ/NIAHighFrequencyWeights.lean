import RWZ.NIAHighFrequencyStability

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

noncomputable def spatialWeight (ν X : ℝ) : ℝ := Real.exp (-ν*|X|)

noncomputable def dominantWave (p : Parity) (X θ : ℝ) : ℝ :=
  if 0≤X then RightJost.piaEndpointParityPhase p else -Real.sin θ

theorem dominant_wave_bound (p : Parity) (X θ : ℝ) : |dominantWave p X θ|≤1 := by
  by_cases hx : 0≤X
  · simp [dominantWave,hx,RightJost.pia_endpoint_parity_phase_abs]
  · simpa [dominantWave,hx] using Real.abs_sin_le_one θ

theorem dominant_coefficient_dictionary (p : Parity) (X Y θ : ℝ) :
    (4*RightJost.piaEndpointParityPhase p*Real.cos θ)*
      dominantWave p X θ*dominantWave p Y θ/(4*Real.pi*modelDenominator θ)=
      signedCoefficient p (dominantChannel X Y) θ := by
  have hd : modelDenominator θ≠0 := (model_denominator_positive _).ne'
  unfold dominantWave dominantChannel
  split_ifs <;> cases p <;>
    simp only [RightJost.piaEndpointParityPhase,signedCoefficient,coefficient,numerator]
  all_goals field_simp [Real.pi_ne_zero,hd]
  all_goals ring

theorem gap_density_dominant_model (p : Parity) (ν X Y : ℝ) :
    gapDensity (4*RightJost.piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)) ν
      (dominantWave p X (2*Real.pi*ν)) (dominantWave p Y (2*Real.pi*ν))
      (modelWaveDenominator (2*Real.pi*ν))=
      ((signedCoefficient p (dominantChannel X Y) (2*Real.pi*ν)/ν:ℝ):ℂ) := by
  have he := congrArg (fun r : ℝ => (r/ν:ℂ)) (dominant_coefficient_dictionary p X Y (2*Real.pi*ν))
  unfold gapDensity
  rw [model_wave_denominator_norm]
  simp only [Complex.conj_ofReal]
  push_cast at he
  push_cast
  convert he using 1
  ring_nf

theorem gap_density_spatial_weights (q ν X Y : ℝ) (x y A : ℂ) :
    gapDensity q ν ((spatialWeight ν X:ℂ)*x) ((spatialWeight ν Y:ℂ)*y) A=
      (Real.exp (-ν*spatialBudget X Y):ℂ)*gapDensity q ν x y A := by
  have he : Real.exp (-ν*spatialBudget X Y)=spatialWeight ν X*spatialWeight ν Y := by
    rw [spatialWeight,spatialWeight,←Real.exp_add]
    congr 1
    unfold spatialBudget
    ring
  rw [he]
  unfold gapDensity
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring_nf

theorem time_weight_factorization (q ν X Y T : ℝ) (x y A : ℂ) :
    (Real.exp (-ν*T):ℂ)*gapDensity q ν x y A=
      (Real.exp (-ν*(T-spatialBudget X Y)):ℂ)*
        gapDensity q ν ((spatialWeight ν X:ℂ)*x) ((spatialWeight ν Y:ℂ)*y) A := by
  rw [gap_density_spatial_weights,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  ring_nf

noncomputable def actualTimeDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (ν X Y T : ℝ) : ℂ :=
  (Real.exp (-ν*T):ℂ)*regularDensity p ell hell 1 ν ν X Y

theorem actual_time_density_weights (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (ν X Y T : ℝ) :
    actualTimeDensity p ell hell ν X Y T=
      (Real.exp (-ν*(T-spatialBudget X Y)):ℂ)*
      gapDensity (niaStrengthReal p ell ν) ν
        ((spatialWeight ν X:ℂ)*normalizedH p ell hell ν X (-(ν:ℂ)))
        ((spatialWeight ν Y:ℂ)*normalizedH p ell hell ν Y (-(ν:ℂ)))
        (normalizedA p ell hell 1 ν (-(ν:ℂ))) := by
  unfold actualTimeDensity
  rw [←normalized_density_eq,time_weight_factorization]

end RWZ.NIAHighFrequency
