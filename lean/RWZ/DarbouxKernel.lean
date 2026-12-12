import RWZ.DarbouxRightFamily
import RWZ.GreenKernelIdentification
import RWZ.PhysicalMass

namespace RWZ
open Filter
open scoped Topology

theorem physical_in_state_parity {L : ℝ} (hL : 6 ≤ L)
    (s : ℂ) (hs : 0 < s.re)
    (H : GreenKernel.ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (Z : GreenKernel.ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (hH : Tendsto (fun X => H.value X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hHp : Tendsto (fun X => deriv H.value X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1))
    (hZ : Tendsto (fun X => Z.value X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hZp : Tendsto (fun X => deriv Z.value X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1)) :
    (fun X => darbouxWave (physicalDarbouxU L) H.value X/((darbouxGamma L:ℂ)+s)) =
      Z.value := by
  have hr := canonical_horizon_unique (physicalRWExpansion L) s hs
    H.hasDeriv_value H.hasDeriv_first hH hHp
  have hz := canonical_horizon_unique (physicalZerilliExpansion ((L-2)/2)
    (by linarith : 2 ≤ (L-2)/2)) s hs Z.hasDeriv_value Z.hasDeriv_first hZ hZp
  rw [hr,hz]
  exact physical_canonical_in_parity hL s hs

/-- The transformed first state is derived for the actual physical equation. -/
theorem physical_darboux_classical_first {L : ℝ} (hL : 6 ≤ L)
    (s : ℂ) (H : GreenKernel.ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (X : ℝ) :
    HasDerivAt (darbouxWave (physicalDarbouxU L) H.value)
      ((physicalDarbouxU L X^2-(darbouxGamma L:ℂ)^2-(Complex.I*s)^2)*H.value X+
        physicalDarbouxU L X*deriv H.value X) X := by
  apply darboux_wave_derivative
  · intro x
    exact (physical_darboux_complex_derivative hL x).differentiableAt.hasDerivAt
  · exact H.hasDeriv_value
  · intro x
    rw [show physicalDarbouxU L x^2-deriv (physicalDarbouxU L) x-
      (darbouxGamma L:ℂ)^2 = (physicalRW L x:ℂ) from
      (physical_darboux_complex_factorization hL x).1.symm]
    convert H.hasDeriv_first x using 1
    have hk : s^2+(Complex.I*s)^2 = 0 := by ring_nf; simp
    linear_combination -H.value x*hk

/-- Once the two actual families are identified, the ordinary physical
Wronskian is unchanged. The frequency factors are derived, not assumed. -/
theorem physical_pair_wronskian_parity {L : ℝ} (hL : 6 ≤ L) (s : ℂ)
    (hm : (darbouxGamma L:ℂ)+s ≠ 0) (hp : (darbouxGamma L:ℂ)-s ≠ 0)
    (H U : GreenKernel.ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (ZH ZU : GreenKernel.ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (heH : (fun X => darbouxWave (physicalDarbouxU L) H.value X/
      ((darbouxGamma L:ℂ)+s)) = ZH.value)
    (heU : (fun X => darbouxWave (physicalDarbouxU L) U.value X/
      ((darbouxGamma L:ℂ)-s)) = ZU.value) :
    GreenKernel.denominator ZH ZU = GreenKernel.denominator H U := by
  have hminus : (darbouxGamma L:ℂ)-Complex.I*(Complex.I*s) = (darbouxGamma L:ℂ)+s := by
    ring_nf; simp [sub_eq_add_neg]
  have hplus : (darbouxGamma L:ℂ)+Complex.I*(Complex.I*s) = (darbouxGamma L:ℂ)-s := by
    ring_nf; simp [sub_eq_add_neg]
  have h := darboux_normalized_wronskian (physicalDarbouxU L 0) (darbouxGamma L)
    (Complex.I*s) (H.value 0) (deriv H.value 0) (U.value 0) (deriv U.value 0)
    (by rwa [hminus]) (by rwa [hplus])
  unfold GreenKernel.denominator GreenKernel.wronskianAt
  rw [←heH,←heU,
    ((physical_darboux_classical_first hL s H 0).div_const ((darbouxGamma L:ℂ)+s)).deriv,
    ((physical_darboux_classical_first hL s U 0).div_const ((darbouxGamma L:ℂ)-s)).deriv]
  simpa only [hminus,hplus,darbouxWave] using h

theorem physical_pair_kernel_parity {L : ℝ} (hL : 6 ≤ L) (s : ℂ)
    (hm : (darbouxGamma L:ℂ)+s ≠ 0) (hp : (darbouxGamma L:ℂ)-s ≠ 0)
    (H U : GreenKernel.ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (ZH ZU : GreenKernel.ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (hW : GreenKernel.denominator H U ≠ 0)
    (heH : (fun X => darbouxWave (physicalDarbouxU L) H.value X/
      ((darbouxGamma L:ℂ)+s)) = ZH.value)
    (heU : (fun X => darbouxWave (physicalDarbouxU L) U.value X/
      ((darbouxGamma L:ℂ)-s)) = ZU.value) (X Y : ℝ) :
    GreenKernel.radialKernel ZH ZU X Y =
      darbouxWave (physicalDarbouxU L) H.value (min X Y)*
        darbouxWave (physicalDarbouxU L) U.value (max X Y)/
        (((darbouxGamma L:ℂ)^2-s^2)*GreenKernel.denominator H U) := by
  unfold GreenKernel.radialKernel GreenKernel.kernel
  rw [physical_pair_wronskian_parity hL s hm hp H U ZH ZU heH heU,←heH,←heU]
  have hC : (darbouxGamma L:ℂ)^2-s^2 ≠ 0 := by
    rw [show (darbouxGamma L:ℂ)^2-s^2 =
      ((darbouxGamma L:ℂ)+s)*((darbouxGamma L:ℂ)-s) by ring]
    exact mul_ne_zero hm hp
  field_simp [hm,hp,hW,hC] <;> ring <;> simp

/-- Physical parity of the complete ordinary kernel, derived from the
defining equations and unit IN/UP states. No family-identification,
Wronskian-factor or Green-parity conclusion is an input hypothesis.
The nonzero RW Wronskian is supplied by the separate inverse construction. -/
theorem physical_jost_pair_kernel_parity {L : ℝ} (hL : 6 ≤ L)
    (s : ℂ) (hs : 0 < s.re) (hp : (darbouxGamma L:ℂ)-s ≠ 0)
    (H U : GreenKernel.ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (ZH ZU : GreenKernel.ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (hW : GreenKernel.denominator H U ≠ 0)
    (hH : Tendsto (fun X => H.value X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
      Tendsto (fun X => deriv H.value X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1))
    (hU : Tendsto (fun X => U.value X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1) ∧
      Tendsto (fun X => deriv U.value X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1))
    (hZH : Tendsto (fun X => ZH.value X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
      Tendsto (fun X => deriv ZH.value X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1))
    (hZU : Tendsto (fun X => ZU.value X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1) ∧
      Tendsto (fun X => deriv ZU.value X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1))
    (X Y : ℝ) :
    GreenKernel.denominator ZH ZU = GreenKernel.denominator H U ∧
    GreenKernel.radialKernel ZH ZU X Y =
      darbouxWave (physicalDarbouxU L) H.value (min X Y)*
        darbouxWave (physicalDarbouxU L) U.value (max X Y)/
        (((darbouxGamma L:ℂ)^2-s^2)*GreenKernel.denominator H U) := by
  have hγ : 0 < darbouxGamma L := by
    unfold darbouxGamma
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hm : (darbouxGamma L:ℂ)+s ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    linarith
  have hi := physical_in_state_parity hL s hs H ZH hH.1 hH.2 hZH.1 hZH.2
  have hu := physical_up_state_parity hL s hs hp U ZU hU.1 hU.2 hZU.1 hZU.2
  exact ⟨physical_pair_wronskian_parity hL s hm hp H U ZH ZU hi hu,
    physical_pair_kernel_parity hL s hm hp H U ZH ZU hW hi hu X Y⟩

/-- Constructed physical IN/UP Green kernels: no boundary, nonzero W,
parity relation or asymptotic estimate is a premise. The explicit domain
is that of the already proved complex Volterra construction. -/
theorem physical_constructed_kernel_parity {L : ℝ} (hL : 6 ≤ L)
    (s : ℂ) (hs : 0 < s.re) (hlarge : L-3/2 < ‖s‖)
    (hp : (darbouxGamma L:ℂ)-s ≠ 0) (X Y : ℝ) :
    let mR : potentialMass (physicalRW L) < ‖s‖ := by rwa [physical_rw_mass hL]
    let mZ : potentialMass (physicalZerilli ((L-2)/2)) < ‖s‖ := by rwa [physical_zerilli_mass hL]
    let IR := GreenKernel.inSolution hs (physical_rw_integrable hL) (physical_rw_continuous L) mR
    let UR := GreenKernel.upSolution hs (physical_rw_integrable hL) (physical_rw_continuous L) mR
    let IZ := GreenKernel.inSolution hs (physical_zerilli_integrable (by linarith : 2 ≤ (L-2)/2))
      (physical_zerilli_continuous (by linarith : 2 ≤ (L-2)/2)) mZ
    let UZ := GreenKernel.upSolution hs (physical_zerilli_integrable (by linarith : 2 ≤ (L-2)/2))
      (physical_zerilli_continuous (by linarith : 2 ≤ (L-2)/2)) mZ
    GreenKernel.denominator IZ UZ = GreenKernel.denominator IR UR ∧
    GreenKernel.radialKernel IZ UZ X Y =
      darbouxWave (physicalDarbouxU L) IR.value (min X Y)*
        darbouxWave (physicalDarbouxU L) UR.value (max X Y)/
        (((darbouxGamma L:ℂ)^2-s^2)*GreenKernel.denominator IR UR) := by
  have mR : potentialMass (physicalRW L) < ‖s‖ := by rwa [physical_rw_mass hL]
  have mZ : potentialMass (physicalZerilli ((L-2)/2)) < ‖s‖ := by rwa [physical_zerilli_mass hL]
  have hs0 : s ≠ 0 := (positive_parameter_nonresonant s hs).1
  have hlam : 2 ≤ (L-2)/2 := by linarith
  dsimp only
  apply physical_jost_pair_kernel_parity hL s hs hp
  · exact GreenKernel.in_up_denominator_ne_zero hs (physical_rw_integrable hL)
      (physical_rw_continuous L) mR
  · exact ⟨complex_horizon_in_unit_boundary hs.le hs0 (physical_rw_integrable hL) mR,
      complex_horizon_in_derivative_unit_boundary hs.le hs0 (physical_rw_integrable hL) mR
        (physical_rw_continuous L)⟩
  · exact ⟨GreenKernel.upSolution_unit_boundary hs (physical_rw_integrable hL) (physical_rw_continuous L) mR,
      GreenKernel.upSolution_derivative_unit_boundary hs (physical_rw_integrable hL) (physical_rw_continuous L) mR⟩
  · exact ⟨complex_horizon_in_unit_boundary hs.le hs0 (physical_zerilli_integrable hlam) mZ,
      complex_horizon_in_derivative_unit_boundary hs.le hs0 (physical_zerilli_integrable hlam) mZ
        (physical_zerilli_continuous hlam)⟩
  · exact ⟨GreenKernel.upSolution_unit_boundary hs (physical_zerilli_integrable hlam) (physical_zerilli_continuous hlam) mZ,
      GreenKernel.upSolution_derivative_unit_boundary hs (physical_zerilli_integrable hlam) (physical_zerilli_continuous hlam) mZ⟩

end RWZ
