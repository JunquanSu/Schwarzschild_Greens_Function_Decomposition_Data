import RWZ.DarbouxFamily
import RWZ.GreenKernelPhysical

namespace RWZ
open Filter
open scoped Topology

/-- Reflection changes both the coordinate and the first derivative sign.
This converts the actual infinity unit state to a horizon unit state. -/
theorem right_unit_state_reflection (s : ℂ) (f : ℝ → ℂ)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hu : Tendsto (fun X => f X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1))
    (hpu : Tendsto (fun X => deriv f X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1)) :
    Tendsto (fun X : ℝ => f (-X)/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X : ℝ => deriv (fun Y : ℝ => f (-Y)) X /
      (s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1) := by
  have h0 := hu.comp tendsto_neg_atBot_atTop
  have h1 := hpu.comp tendsto_neg_atBot_atTop
  constructor
  · simpa only [Function.comp_def,Complex.ofReal_neg,neg_mul_neg] using h0
  · apply h1.congr'
    filter_upwards [] with X
    have hd := (hf (-X)).scomp X (hasDerivAt_id X).neg
    have hd' : HasDerivAt (fun Y : ℝ => f (-Y)) (-deriv f (-X)) X := by
      simpa only [Function.comp_def,neg_smul,one_smul] using hd
    rw [hd'.deriv]
    simp only [Function.comp_def,Complex.ofReal_neg,neg_mul_neg,neg_smul,one_smul]
    ring

theorem right_classical_unit_unique {V : ℝ → ℝ} (hV : Continuous V)
    (s : ℂ) (hs : 0 < s.re)
    (F G : GreenKernel.ClassicalSolution (fun X => s^2+(V X:ℂ)))
    (hF : Tendsto (fun X => F.value X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1))
    (hFp : Tendsto (fun X => deriv F.value X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1))
    (hG : Tendsto (fun X => G.value X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1))
    (hGp : Tendsto (fun X => deriv G.value X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1)) :
    F.value = G.value := by
  let FR := GreenKernel.reflectedSolution F
  let GR := GreenKernel.reflectedSolution G
  have hFu := right_unit_state_reflection s F.value F.hasDeriv_value hF hFp
  have hGu := right_unit_state_reflection s G.value G.hasDeriv_value hG hGp
  have he := canonical_horizon_boundary_unique (hV.comp continuous_neg) s hs
    FR.hasDeriv_value FR.hasDeriv_first GR.hasDeriv_value GR.hasDeriv_first
    hFu.1 hFu.2 hGu.1 hGu.2
  funext X
  have hx := congrFun he (-X)
  simpa only [FR,GR,GreenKernel.reflectedSolution,neg_neg] using hx

/-- The actual physical right-boundary solutions have the ordinary Darboux
relation. Equations and unit states define the two solutions; no transformed
estimate or desired family identification is a premise. -/
theorem physical_up_state_parity {L : ℝ} (hL : 6 ≤ L)
    (s : ℂ) (hs : 0 < s.re) (hn : (darbouxGamma L:ℂ)-s ≠ 0)
    (H : GreenKernel.ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)))
    (Z : GreenKernel.ClassicalSolution (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)))
    (hH : Tendsto (fun X => H.value X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1))
    (hHp : Tendsto (fun X => deriv H.value X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1))
    (hZ : Tendsto (fun X => Z.value X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1))
    (hZp : Tendsto (fun X => deriv Z.value X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1)) :
    (fun X => darbouxWave (physicalDarbouxU L) H.value X/((darbouxGamma L:ℂ)-s)) =
      Z.value := by
  let U := physicalDarbouxU L
  let γ : ℂ := darbouxGamma L
  let k := Complex.I*s
  let F := fun X => darbouxWave U H.value X/(γ-s)
  have hs0 : s ≠ 0 := (positive_parameter_nonresonant s hs).1
  have hns : γ+(-s) ≠ 0 := hn
  have hk : s^2+k^2 = 0 := by dsimp [k]; ring_nf; simp
  have hU (X : ℝ) : HasDerivAt U (deriv U X) X :=
    (physical_darboux_complex_derivative hL X).differentiableAt.hasDerivAt
  have hfr (X : ℝ) : HasDerivAt (deriv H.value)
      (((physicalRW L X:ℂ)-k^2)*H.value X) X := by
    convert H.hasDeriv_first X using 1
    linear_combination -H.value X*hk
  have hff (X : ℝ) : HasDerivAt (deriv H.value)
      ((U X^2-deriv U X-γ^2-k^2)*H.value X) X := by
    rw [show U X^2-deriv U X-γ^2 = (physicalRW L X:ℂ) from
      (physical_darboux_complex_factorization hL X).1.symm]
    exact hfr X
  have hd := darboux_wave_derivative U H.value γ k hU H.hasDeriv_value hff
  have hFd (X : ℝ) : HasDerivAt F (deriv F X) X :=
    ((hd X).div_const (γ-s)).differentiableAt.hasDerivAt
  have he : deriv F = fun X => deriv (darbouxWave U H.value) X/(γ-s) := by
    funext X
    exact ((hd X).differentiableAt.hasDerivAt.div_const (γ-s)).deriv
  have hFdd (X : ℝ) : HasDerivAt (deriv F)
      ((s^2+(physicalZerilli ((L-2)/2) X:ℂ))*F X) X := by
    rw [he]
    have h := (physical_darboux_wave_equation hL k H.value H.hasDeriv_value hfr X).div_const (γ-s)
    convert h using 1
    dsimp [F]
    linear_combination (darbouxWave U H.value X/(γ-s))*hk
  let Fc := GreenKernel.classicalOfState
    (show Continuous (fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ)) by
      exact continuous_const.add (Complex.continuous_ofReal.comp
        (physical_zerilli_continuous (by linarith : 2 ≤ (L-2)/2)))) F hFd hFdd
  have hdf : Tendsto (fun X => deriv H.value X/Complex.exp ((-s)*(X:ℂ)))
      atTop (𝓝 (-s)) := by
    have ht := hHp.const_mul (-s)
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [] with X
    field_simp [hs0] <;> ring
  have hUl : Tendsto U atTop (𝓝 γ) := (physical_darboux_complex_endpoint_limits hL).2
  have hFu := darboux_unit_endpoint U H.value γ (-s) hns hUl hH hdf
  have hFpu := darboux_unit_derivative_endpoint U H.value γ k (-s)
    (neg_ne_zero.mpr hs0) hns (by simpa only [neg_sq] using hk)
    hU H.hasDeriv_value hff hUl hH hdf
  exact right_classical_unit_unique (physical_zerilli_continuous (by linarith : 2 ≤ (L-2)/2))
    s hs Fc Z hFu hFpu hZ hZp

end RWZ
