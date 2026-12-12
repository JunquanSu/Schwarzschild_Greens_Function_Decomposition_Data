import RWZ.QNMPairedSurvivor

namespace RWZ.QNMPairedSurvivor.Controls
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

theorem coefficient_count_two : coefficient 2 0= -3*(Real.pi:ℂ) := by
  unfold coefficient
  push_cast
  ring

theorem count_three_geometries :
    negCount 1 2=0 ∧negCount (-1) 2=1 ∧negCount 2 (-1)=1 ∧negCount (-1) (-2)=2 := by
  norm_num [negCount]

theorem planted_imaginary_pair :
    (Complex.I*(2:ℂ))*((3:ℂ)-Complex.I*(5:ℂ))+
      conj ((Complex.I*(2:ℂ))*((3:ℂ)-Complex.I*(5:ℂ)))=20 := by
  convert imaginary_product_pair 2 3 5 using 1;norm_num

theorem actual_ell2_phasezero_rw :
    ¬∃L : ℂ,Tendsto (PhysicalQNMPaired.pairedPartialSum 2 (by decide) 0
      (Real.pi/height) (Real.pi/height) (Real.pi/height)) atTop (𝓝 L) := by
  have hh : 0<height := lt_trans (by norm_num) height_clearance
  have hp : 0<Real.pi/height := div_pos Real.pi_pos hh
  exact actual_rw_strict_early 2 (by decide) hp.ne' hp.ne'
    (by rw [abs_of_pos hp];linarith) 0

theorem actual_ell2_phasezero_z :
    ¬∃L : ℂ,Tendsto (PolarQNMPaired.pairedPartialSum 2 (by decide) 0
      (Real.pi/height) (Real.pi/height) (Real.pi/height)) atTop (𝓝 L) := by
  have hh : 0<height := lt_trans (by norm_num) height_clearance
  have hp : 0<Real.pi/height := div_pos Real.pi_pos hh
  exact actual_z_strict_early 2 (by decide) hp.ne' hp.ne'
    (by rw [abs_of_pos hp];linarith) 0

theorem phasezero_witness :
    0<Real.pi/height ∧Real.sin (height*(Real.pi/height-
      (|Real.pi/height|+|Real.pi/height|)))=0 := by
  have hh : 0<height := lt_trans (by norm_num) height_clearance
  have hp : 0<Real.pi/height := div_pos Real.pi_pos hh
  refine ⟨hp,?_⟩
  rw [abs_of_pos hp,show height*(Real.pi/height-(Real.pi/height+Real.pi/height))= -Real.pi by field_simp;ring,
    Real.sin_neg,Real.sin_pi,neg_zero]

theorem actual_ell2_cross_early :
    ¬∃L : ℂ,Tendsto (PhysicalQNMPaired.pairedPartialSum 2 (by decide) 0 (-1) 2 0) atTop (𝓝 L) :=
  actual_rw_strict_early 2 (by decide) (by norm_num) (by norm_num) (by norm_num) 0

theorem actual_ell2_left_early :
    ¬∃L : ℂ,Tendsto (PolarQNMPaired.pairedPartialSum 2 (by decide) 0 (-1) (-2) 0) atTop (𝓝 L) :=
  actual_z_strict_early 2 (by decide) (by norm_num) (by norm_num) (by norm_num) 0

/-- Corrupt coefficient count, erased actual-mu shift and wrong signed
conjugate pairing are rejected by the same finite algebra interface. -/
example : True := by
  fail_if_success have h : coefficient 2 0=0 := coefficient_count_two
  fail_if_success have h : negCount (-1) 2=0 := count_three_geometries.2.1
  fail_if_success
    have h : (Complex.I*(2:ℂ))*((3:ℂ)-Complex.I*(5:ℂ))-
      conj ((Complex.I*(2:ℂ))*((3:ℂ)-Complex.I*(5:ℂ)))=20 := planted_imaginary_pair
  trivial

end RWZ.QNMPairedSurvivor.Controls
