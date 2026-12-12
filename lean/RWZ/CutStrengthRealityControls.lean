import RWZ.CutStrengthReality

namespace RWZ
open Complex ExteriorJost
open scoped ComplexConjugate

/-- Synthetic conjugate DOWN frame, not an evaluated physical coefficient.
At nu=3/2 its common positive companion has state (3,-9), W=-3. -/
noncomputable def cutRealityFrameStrength : ℂ :=
  wronskian (1+Complex.I) (-2-3*Complex.I) (1-Complex.I) (-2+3*Complex.I)/(-3)

theorem cut_reality_frame_qp : cutRealityFrameStrength = -(2/3:ℂ)*Complex.I := by
  norm_num [cutRealityFrameStrength,wronskian]
  <;> ring

theorem cut_reality_frame_qn : (Complex.I*cutRealityFrameStrength).re = (2/3:ℝ) := by
  rw [cut_reality_frame_qp]
  norm_num

theorem cut_reality_frame_basis_W : wronskian (1+Complex.I) (-2-3*Complex.I) 3 (-9) = (-3:ℂ) := by
  norm_num [wronskian]
  <;> ring

theorem cut_reality_frame_value_jump :
    (1+Complex.I)-(1-Complex.I) = Complex.I*((Complex.I*cutRealityFrameStrength).re:ℂ)*3 := by
  rw [cut_reality_frame_qn]
  norm_num
  <;> ring

theorem cut_reality_frame_first_jump :
    (-2-3*Complex.I)-(-2+3*Complex.I) = Complex.I*((Complex.I*cutRealityFrameStrength).re:ℂ)*(-9) := by
  rw [cut_reality_frame_qn]
  norm_num
  <;> ring

theorem cut_reality_frame_wrong_sign_rejected :
    (1+Complex.I)-(1-Complex.I) ≠ -Complex.I*((Complex.I*cutRealityFrameStrength).re:ℂ)*3 := by
  rw [cut_reality_frame_qn]
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem cut_reality_free_rows (z : ℂ) (x : ℝ) :
    wave (fun _ => 0) (conj z) x = conj (wave (fun _ => 0) z x) ∧
      wavePrime (fun _ => 0) (conj z) x = conj (wavePrime (fun _ => 0) z x) := by
  simp [zero_wave,zero_wave_prime,←Complex.exp_conj]

theorem cut_reality_actual_RW2 :
    Complex.I*RightJost.piaStrength .axial 2 (3/2) = (niaStrengthReal .axial 2 (3/2):ℂ) :=
  cut_strength_i_pia_real .axial 2 (by decide) (by norm_num)

theorem cut_reality_actual_Z3 :
    Complex.I*RightJost.piaStrength .polar 3 (3/2) = (niaStrengthReal .polar 3 (3/2):ℂ) :=
  cut_strength_i_pia_real .polar 3 (by decide) (by norm_num)

end RWZ
