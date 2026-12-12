import RWZ.PhysicalQNMPairedPhase

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

theorem exceptional_time_iff (X Y T : ℝ) :
    Real.sin (height*(T-X-Y)) = 0 ↔ ∃ m : ℤ, T=X+Y+(m:ℝ)*Real.pi/height := by
  have hh : 0 < height := lt_trans (by norm_num) height_clearance
  constructor
  · intro hs
    obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hs
    refine ⟨m,?_⟩
    have he : T-X-Y=(m:ℝ)*Real.pi/height := by
      apply (eq_div_iff hh.ne').mpr
      nlinarith
    linarith
  · rintro ⟨m,rfl⟩
    have he : height*(X+Y+(m:ℝ)*Real.pi/height-X-Y)=(m:ℝ)*Real.pi := by field_simp; ring
    rw [he]
    exact Real.sin_int_mul_pi m

theorem exceptional_negative_gap (m : ℕ) :
    Real.sin (height*(-((m:ℝ)*Real.pi/height))) = 0 := by
  have hh : height ≠ 0 := ne_of_gt (lt_trans (by norm_num) height_clearance)
  rw [show height*(-((m:ℝ)*Real.pi/height)) = -((m:ℝ)*Real.pi) by field_simp; ring,
    Real.sin_neg,Real.sin_nat_mul_pi,neg_zero]

theorem leadingMode_norm (n : ℕ) (δ : ℝ) : ‖leadingMode n δ‖ = phaseScale := by
  rw [leadingMode,norm_mul,Complex.norm_exp,center_leading_amplitude_norm]
  have he : (-Complex.I*(height:ℂ)*(δ:ℂ)).re=0 := by simp [Complex.mul_re,Complex.mul_im]
  rw [he,Real.exp_zero,one_mul]

/-- A PLANTED MODEL control, not an actual RW family. At the exceptional
strict-outside time its leading pair is zero, despite nonzero individual
leading modes. Thus a mere upper error estimate cannot prove divergence. -/
noncomputable def cancellationControl (n : ℕ) : ℂ :=
  Complex.exp ((realCenter n:ℂ)*((Real.pi/height:ℝ):ℂ))/(realCenter n:ℂ)*
    leadingPair n (-Real.pi/height)

theorem cancellationControl_zero (n : ℕ) : cancellationControl n = 0 := by
  have hh := leadingPair_zero_iff n (-Real.pi/height)
  have he : Real.sin (height*(-Real.pi/height))=0 := by
    simpa only [Nat.cast_one,one_mul,neg_div] using exceptional_negative_gap 1
  simp only [cancellationControl,hh.mpr he,mul_zero]

theorem cancellationControl_converges :
    Summable (fun n => ‖cancellationControl n‖) := by
  simpa only [cancellationControl_zero,norm_zero] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))

theorem exceptional_strict_outside_example :
    0 < Real.pi/(2*height) ∧ (0:ℝ) < Real.pi/(2*height)+Real.pi/(2*height) ∧
      Real.sin (height*(0-Real.pi/(2*height)-Real.pi/(2*height))) = 0 := by
  have hh : 0 < height := lt_trans (by norm_num) height_clearance
  have hx : 0 < Real.pi/(2*height) := by positivity
  refine ⟨hx,by linarith,?_⟩
  rw [show height*(0-Real.pi/(2*height)-Real.pi/(2*height)) = -Real.pi by field_simp; ring,
    Real.sin_neg,Real.sin_pi,neg_zero]

theorem nonzero_individual_leading_at_exception (n : ℕ) : leadingMode n (-Real.pi/height) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [leadingMode_norm]
  exact phaseScale_pos

end RWZ.PhysicalQNMPaired
