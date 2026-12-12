import RWZ.DarbouxSpacetimeContactTest

/-! Conditions derived for the arbitrary two-variable source family and
compact diagonal FTC. Parameter integration belongs to CompactSourceParameter. -/
namespace RWZ.DarbouxSpacetimeContact
open Set Filter MeasureTheory GreenKernel PhysicalCompactInverse
open scoped Topology ContDiff

/-- Actual S is C1 from its proved derivative and explicit rational formula. -/
theorem super_C1 {L : ℝ} (hL : 6≤L) : ContDiff ℝ 1 (physicalDarbouxU L) := by
  have hden (X : ℝ) : L-2+3*exteriorZ X≠0 :=
    (darboux_denominator_positive hL (exterior_z_mem X).1).ne'
  have hzc : Continuous exteriorZ := continuous_iff_continuousAt.mpr (fun X => (exterior_z_derivative X).continuousAt)
  have hc : Continuous (fun X => darbouxUX L (exteriorZ X)) := by
    unfold darbouxUX darbouxUz
    have hd : Continuous (fun X =>
        3*((2*exteriorZ X-3*exteriorZ X^2)*(L-2+3*exteriorZ X)-
          3*exteriorZ X^2*(1-exteriorZ X))/(L-2+3*exteriorZ X)^2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun X => pow_ne_zero 2 (hden X))
    exact ((hzc.pow 2).mul (continuous_const.sub hzc)).neg.mul hd
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun X => (physical_darboux_complex_derivative hL X).differentiableAt,?_⟩
  have he : deriv (physicalDarbouxU L)=fun X => (darbouxUX L (exteriorZ X):ℂ) :=
    funext (fun X => (physical_darboux_complex_derivative hL X).deriv)
  rw [he]
  exact Complex.continuous_ofReal.comp hc

/-- This source family satisfies the C1 parameter helper's actual inputs. -/
theorem sourceTest_C1 {S : ℝ → ℂ} (hS : ContDiff ℝ 1 S)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ 1 (sourceTest S Φ) := by
  have hy : ContDiff ℝ 1 (dy Φ) := (contDiff_infty.mp (dy_smooth hΦ)) 1
  have hp : ContDiff ℝ 1 Φ := (contDiff_infty.mp hΦ) 1
  exact hy.neg.add ((hS.comp contDiff_snd).mul hp)

/-- Compact support kills the integral of the TOTAL diagonal derivative. -/
theorem compact_derivative_integral {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) :
    Integrable (deriv G) ∧ (∫ X, deriv G X)=0 := by
  have hc : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  have hi : Integrable (deriv G) := hc.integrable_of_hasCompactSupport hGc.deriv
  let K := tsupport G ∪ tsupport (deriv G)
  have hK : IsCompact K := hGc.isCompact.union hGc.deriv.isCompact
  obtain ⟨l,hl⟩ := hK.bddBelow
  obtain ⟨u,hu⟩ := hK.bddAbove
  let a := l-1
  let b := u+1
  have hGa : G a=0 := by
    apply Classical.byContradiction
    intro hn
    have := hl (Or.inl (subset_tsupport G hn))
    dsimp [a] at this
    linarith
  have hGb : G b=0 := by
    apply Classical.byContradiction
    intro hn
    have := hu (Or.inl (subset_tsupport G hn))
    dsimp [b] at this
    linarith
  have hsupp : Function.support (deriv G)⊆Ioc a b := by
    intro X hX
    have hk : X∈K := Or.inr (subset_tsupport (deriv G) hX)
    have h1 := hl hk
    have h2 := hu hk
    dsimp [a,b]
    exact ⟨by linarith,by linarith⟩
  refine ⟨hi,?_⟩
  rw [←intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun X _ => (hG.differentiable (by norm_num) X).hasDerivAt) (hc.intervalIntegrable a b)]
  rw [hGa,hGb,sub_self]

end RWZ.DarbouxSpacetimeContact
