import RWZ.Darboux
import RWZ.PhysicalFrobeniusPropagation

/-! Physical horizon-family parity identification from actual equations
and both unit boundary-state limits. No matching estimate is a premise. -/
namespace RWZ
open Filter
open scoped Topology

theorem darboux_unit_derivative_endpoint {l : Filter ℝ}
    (U f : ℝ → ℂ) (γ k c : ℂ) (hc : c ≠ 0) (hn : γ+c ≠ 0)
    (hc2 : c^2+k^2 = 0)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f)
      ((U X^2-deriv U X-γ^2-k^2)*f X) X)
    (hUlim : Tendsto U l (𝓝 γ))
    (hflim : Tendsto (fun X => f X/Complex.exp (c*(X:ℂ))) l (𝓝 1))
    (hdflim : Tendsto (fun X => deriv f X/Complex.exp (c*(X:ℂ))) l (𝓝 c)) :
    Tendsto (fun X => deriv (fun X => darbouxWave U f X/(γ+c)) X /
      (c*Complex.exp (c*(X:ℂ)))) l (𝓝 1) := by
  have hd (X : ℝ) := (darboux_wave_derivative U f γ k hU hf hfdd X).div_const (γ+c)
  have he : (fun X => deriv (fun X => darbouxWave U f X/(γ+c)) X /
      (c*Complex.exp (c*(X:ℂ)))) =
      (fun X => ((U X^2-γ^2-k^2)*(f X/Complex.exp (c*(X:ℂ)))+
        U X*(deriv f X/Complex.exp (c*(X:ℂ))))/(c*(γ+c))) := by
    funext X
    rw [(hd X).deriv]
    field_simp [hc,hn,Complex.exp_ne_zero] <;> ring <;> simp
  rw [he]
  have ht := ((((hUlim.pow 2).sub_const (γ^2)).sub_const (k^2)).mul hflim |>.add
    (hUlim.mul hdflim)).div_const (c*(γ+c))
  have heq : ((γ^2-γ^2-k^2)*1+γ*c)/(c*(γ+c)) = (1:ℂ) := by
    field_simp [hc,hn]
    linear_combination -hc2
  simpa only [heq] using ht

/-- Identification of the actual canonical IN families, for every upper-
half-plane frequency k=i*s and every finite real X. Both unit state limits
and the actual Zerilli equation are derived before uniqueness is applied.
No global potential-mass cutoff or transformed-family premise occurs. -/
theorem physical_canonical_in_parity {L : ℝ} (hL : 6 ≤ L)
    (s : ℂ) (hs : 0 < s.re) :
    (fun X => darbouxWave (physicalDarbouxU L) (physicalRWCanonicalHorizon L s) X /
      ((darbouxGamma L:ℂ)+s)) =
        physicalZerilliCanonicalHorizon ((L-2)/2) (by linarith) s := by
  let dR := physicalRWExpansion L
  let dZ := physicalZerilliExpansion ((L-2)/2) (by linarith : 2 ≤ (L-2)/2)
  let H := canonicalHorizon dR s
  let U := physicalDarbouxU L
  let γ : ℂ := darbouxGamma L
  let k := Complex.I*s
  let F := fun X => darbouxWave U H X/(γ+s)
  have hs0 : s ≠ 0 := (positive_parameter_nonresonant s hs).1
  have hγ : 0 < darbouxGamma L := by
    unfold darbouxGamma
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hn : γ+s ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [γ,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    linarith
  have hk : s^2+k^2 = 0 := by dsimp [k]; ring_nf; simp
  have hf (X : ℝ) : HasDerivAt H (deriv H X) X :=
    (continued_horizon_derivative dR.continuous dR.w (horizonExpansionAnchor dR) s X).differentiableAt.hasDerivAt
  have hU (X : ℝ) : HasDerivAt U (deriv U X) X :=
    (physical_darboux_complex_derivative hL X).differentiableAt.hasDerivAt
  have hfr (X : ℝ) : HasDerivAt (deriv H) (((physicalRW L X:ℂ)-k^2)*H X) X := by
    have h := canonical_horizon_ode dR s X
    convert h using 1
    change ((physicalRW L X:ℂ)-k^2)*H X = (s^2+(physicalRW L X:ℂ))*H X
    linear_combination -H X*hk
  have hff (X : ℝ) : HasDerivAt (deriv H)
      ((U X^2-deriv U X-γ^2-k^2)*H X) X := by
    rw [show U X^2-deriv U X-γ^2 = (physicalRW L X:ℂ) from
      (physical_darboux_complex_factorization hL X).1.symm]
    exact hfr X
  have hd := darboux_wave_derivative U H γ k hU hf hff
  have hF (X : ℝ) : HasDerivAt F (deriv F X) X :=
    ((hd X).div_const (γ+s)).differentiableAt.hasDerivAt
  have he : deriv F = (fun X => deriv (darbouxWave U H) X/(γ+s)) := by
    funext X
    exact ((hd X).differentiableAt.hasDerivAt.div_const (γ+s)).deriv
  have hFdd (X : ℝ) : HasDerivAt (deriv F)
      ((s^2+(dZ.V X:ℂ))*F X) X := by
    rw [he]
    have h := (physical_darboux_wave_equation hL k H hf hfr X).div_const (γ+s)
    convert h using 1
    change (s^2+(physicalZerilli ((L-2)/2) X:ℂ))*F X =
      (((physicalZerilli ((L-2)/2) X:ℂ)-k^2)*darbouxWave U H X)/(γ+s)
    dsimp [F]
    linear_combination (darbouxWave U H X/(γ+s))*hk
  have hu := canonical_horizon_unit_state dR s hs
  have hdf : Tendsto (fun X => deriv H X/Complex.exp (s*(X:ℂ)))
      atBot (𝓝 s) := by
    have ht := hu.2.const_mul s
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [] with X
    dsimp only [H]
    field_simp [hs0] <;> ring
  have hUl : Tendsto U atBot (𝓝 γ) := (physical_darboux_complex_endpoint_limits hL).1
  have hFu := darboux_unit_endpoint U H γ s hn hUl hu.1 hdf
  have hFpu := darboux_unit_derivative_endpoint U H γ k s hs0 hn hk hU hf hff hUl hu.1 hdf
  exact canonical_horizon_unique dZ s hs hF hFdd hFu hFpu

end RWZ
