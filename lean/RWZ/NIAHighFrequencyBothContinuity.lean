import RWZ.NIAHighFrequencyBothRate

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel MeasureTheory
open scoped Topology ComplexConjugate

theorem actual_density_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell) (X Y T : ℝ) :
    ∃ ν0 : ℝ, 0<ν0 ∧ ContinuousOn (fun ν => actualTimeDensity p ell hell ν X Y T) (Ioi ν0) := by
  obtain ⟨νa,C,hνa,hC,ha⟩ := actual_denominator p ell hell
  let ν0 := max νa (PhysicalIncidenceProjector.threshold p ell 1)
  refine ⟨ν0,lt_of_lt_of_le hνa (le_max_left _ _),?_⟩
  intro ν hν
  have hνa' : νa≤ν := ((le_max_left _ _).trans hν.le)
  have hνp : 0<ν := hνa.trans_le hνa'
  have hνj : PhysicalIncidenceProjector.threshold p ell 1<ν := (le_max_right _ _).trans_lt hν
  have hx := moving_normalized_h_continuous p ell hell hνj X
  have hy := moving_normalized_h_continuous p ell hell hνj Y
  have hA := moving_normalized_a_continuous p ell hell hνj
  have hq := (real_strength_continuous p ell hell).continuousAt (isOpen_Ioi.mem_nhds hνp)
  have hqc := Complex.continuous_ofReal.continuousAt.comp hq
  have hyc := Complex.continuous_conj.continuousAt.comp hy
  have hAc := Complex.continuous_ofReal.continuousAt.comp (hA.norm.pow 2)
  have hnA : normalizedA p ell hell 1 ν (-(ν:ℂ))≠0 :=
    mul_ne_zero (normalizing_phase_nonzero _) (ha ν hνa').2.2
  have hden : 4*(Real.pi:ℂ)*(ν:ℂ)*((‖normalizedA p ell hell 1 ν (-(ν:ℂ))‖^2:ℝ):ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hνp.ne'))
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnA)))
  have hd := (((hqc.mul hx).mul hyc).div
    ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul hAc) hden)
  have he : ContinuousAt (fun u : ℝ => (Real.exp (-u*T):ℂ)) ν := by fun_prop
  have ht := he.mul hd
  apply ContinuousAt.continuousWithinAt
  convert ht using 1
  funext u
  rw [actualTimeDensity,←normalized_density_eq]
  rfl

end RWZ.NIAHighFrequency
