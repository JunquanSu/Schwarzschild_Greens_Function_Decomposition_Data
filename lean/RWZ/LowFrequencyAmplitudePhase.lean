import RWZ.LowFrequencyAmplitudeCoulomb

namespace RWZ
open Set Filter Complex
open scoped Topology

/-- Exact factorization of the ACTUAL tortoise outgoing phase. The logs
share the sheet inherited from s; positive real rho never changes its arg. -/
theorem low_frequency_amplitude_actual_phase_factorization {s : ℂ} (hs : s ≠ 0) (X : ℝ) :
    Complex.exp (-s*(X:ℂ)) =
      Complex.exp (-s*(exteriorRho X:ℂ))*lowFrequencyAmplitudeCoulomb s*
        Complex.exp (-s*Complex.log (s*(exteriorRho X:ℂ)))*
        Complex.exp (-s*((Real.log (1-1/exteriorRho X):ℝ):ℂ)) := by
  have hr := exterior_rho_gt_one X
  have hr0 : 0 < exteriorRho X := lt_trans zero_lt_one hr
  have ht := exterior_inverse X
  have hf : 0 < 1-1/exteriorRho X := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hr0).mpr (by simpa using hr)
  have hl : Real.log (exteriorRho X)+Real.log (1-1/exteriorRho X) = Real.log (exteriorRho X-1) := by
    rw [←Real.log_mul hr0.ne' hf.ne']
    congr 1
    field_simp
  rw [Complex.log_mul_ofReal _ hr0 s hs]
  dsimp only [lowFrequencyAmplitudeCoulomb]
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  have htc : (exteriorRho X:ℂ)+((Real.log (exteriorRho X-1):ℝ):ℂ)=(X:ℂ) := by
    exact_mod_cast (show exteriorRho X+Real.log (exteriorRho X-1)=X from ht)
  have hlc := congrArg (fun x : ℝ => (x:ℂ)) hl
  push_cast at hlc
  linear_combination s*htc+s*hlc

noncomputable def lowFrequencyAmplitudeCoulombBank (σ ν : ℝ) : ℂ :=
  Complex.exp (-(ν:ℂ)*((Real.log ν:ℂ)-(σ:ℂ)*(Real.pi:ℂ)*Complex.I))

/-- sigma+ is the right k bank: s=-nu-i0, Log argument -pi. This is a
phase-only lateral statement, not an actual UP lateral matching theorem. -/
theorem low_frequency_amplitude_coulomb_right_lateral {ν : ℝ} (hν : 0 < ν) :
    Tendsto lowFrequencyAmplitudeCoulomb (𝓝[{s : ℂ | s.im < 0}] (-(ν:ℂ)))
      (𝓝 (lowFrequencyAmplitudeCoulombBank 1 ν)) := by
  have hl := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z:=-(ν:ℂ)) (by simpa using neg_neg_of_pos hν) (by simp)
  have hs : Tendsto (fun s : ℂ => s) (𝓝[{s : ℂ | s.im < 0}] (-(ν:ℂ))) (𝓝 (-(ν:ℂ))) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (Complex.continuous_exp.tendsto _).comp (hs.mul hl)
  simpa [lowFrequencyAmplitudeCoulomb,lowFrequencyAmplitudeCoulombBank,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν] using h

/-- sigma- is the left k bank: s=-nu+i0, Log argument +pi. -/
theorem low_frequency_amplitude_coulomb_left_lateral {ν : ℝ} (hν : 0 < ν) :
    Tendsto lowFrequencyAmplitudeCoulomb (𝓝[{s : ℂ | 0 ≤ s.im}] (-(ν:ℂ)))
      (𝓝 (lowFrequencyAmplitudeCoulombBank (-1) ν)) := by
  have hl := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z:=-(ν:ℂ)) (by simpa using neg_neg_of_pos hν) (by simp)
  have hs : Tendsto (fun s : ℂ => s) (𝓝[{s : ℂ | 0 ≤ s.im}] (-(ν:ℂ))) (𝓝 (-(ν:ℂ))) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (Complex.continuous_exp.tendsto _).comp (hs.mul hl)
  simpa [lowFrequencyAmplitudeCoulomb,lowFrequencyAmplitudeCoulombBank,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν,sub_eq_add_neg] using h

/-- Exact right/left Coulomb phase ratio, with the user's bank orientation.
No actual qN coefficient or shared UP remainder is concluded. -/
theorem low_frequency_amplitude_coulomb_bank_ratio (ν : ℝ) :
    lowFrequencyAmplitudeCoulombBank 1 ν/lowFrequencyAmplitudeCoulombBank (-1) ν =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(ν:ℂ)) := by
  unfold lowFrequencyAmplitudeCoulombBank
  rw [←Complex.exp_sub]
  congr 1
  push_cast
  ring

end RWZ
