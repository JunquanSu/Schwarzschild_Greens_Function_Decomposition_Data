import RWZ.SpectralAxisBlockPhysical

namespace RWZ.SpectralAxisBlock.Controls
open Complex Filter Set
open scoped Topology

theorem ell2_gamma : darbouxGamma (multipoleL 2)=4 := by norm_num [darbouxGamma,multipoleL]

theorem actual_AS_common_coefficient (T X Y : ℝ) :
    ∃β : ℂ,β=I*Complex.exp (-(4:ℂ)*(T:ℂ))*waeZResidue 2 X Y ∧ β≠0 := by
  obtain ⟨β,d,hd,hAS,hn,hrest⟩ := actual_axis_block_restoration .polar 2 (by decide) (v:=4) (by norm_num) T X Y
  have he := hAS ell2_gamma.symm
  have hs : SpectralContourCompletion.asResidueS .polar 2 X Y=waeZResidue 2 X Y := by
    simp [SpectralContourCompletion.asResidueS]
  rw [hs] at he
  refine ⟨β,he,?_⟩
  rw [he]
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    (wae_polar_residue_nonzero 2 (by decide) X Y)

theorem actual_nonAS_zero_coefficient (p : Parity) (T X Y : ℝ) :
    ∃β : ℂ,β=0 := by
  obtain ⟨β,d,hd,hAS,hn,hrest⟩ := actual_axis_block_restoration p 2 (by decide) (v:=1/4) (by norm_num) T X Y
  exact ⟨β,hn (by rw [ell2_gamma];norm_num)⟩

theorem correct_clockwise_weight (z : ℂ) : (-I)*(I*z)=z := by
  rw [←mul_assoc]
  norm_num

theorem wrong_clockwise_weight_rejected {z : ℂ} (hz : z≠0) : I*(I*z)≠z := by
  rw [←mul_assoc]
  norm_num
  intro he
  have h : z=0 := by linear_combination -(1/2:ℂ)*he
  exact hz h

end RWZ.SpectralAxisBlock.Controls
