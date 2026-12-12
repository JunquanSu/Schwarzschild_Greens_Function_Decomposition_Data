import RWZ.LowFrequencyBranchFirstMatchedPoint

namespace RWZ.LowFrequencyBranchFirst.Matched
open Set Filter
open scoped Topology

noncomputable def logFactor (σ R : ℝ) : ℂ :=
  (Real.log (frequency R):ℂ)-((σ*Real.pi:ℝ):ℂ)*Complex.I

private theorem pole_log_algebra (s r α L K J C : ℂ) (hs : s≠0) (hr : r≠0) :
    (s*(C-(-α/(s*r)+L+K+J))-α/r)/s+L=C-K-J := by
  field_simp [hs,hr]
  ring

/-- The actual free endpoint has one renormalized finite part on both
actual matching curves. The double pole and principal-log bank phase
are consumed exactly, not fitted or imposed as a scalar premise. -/
theorem actual_free_renormalized_endpoint_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ K : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      Tendsto (fun R : ℝ =>
        (laplace R*(FreePath.closedInfinity ell-FreePath.closedPrimitive ell (point A σ R))-
          ZeroTail.poleCoefficient ell/radius A σ R)/laplace R+
            logFactor σ R+Complex.log (radius A σ R)) atTop
        (𝓝 (FreePath.closedInfinity ell-K)) := by
  obtain ⟨r0,hr0,K,hgerm⟩ := FreePath.actual_closed_primitive_germ ell (by omega)
  refine ⟨K,fun A hA σ hσ => ?_⟩
  have hj := (FreePath.actual_regular_primitive_continuous ell (by omega)).tendsto.comp
    (actual_point_zero hA hσ)
  rw [FreePath.actual_regular_primitive_zero] at hj
  have hh := (tendsto_const_nhds (x:=FreePath.closedInfinity ell-K)).sub hj
  simp only [sub_zero] at hh
  apply hh.congr'
  have hn : Tendsto (fun R : ℝ => ‖point A σ R‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (actual_point_zero hA hσ).norm
  filter_upwards [actual_point_right_eventually hA hσ,hn.eventually_lt_const hr0,
    actual_point_log_eventually hA hσ] with R hright hsmall hlog
  have hp := hgerm (point A σ R) hsmall hright
  have hpne : point A σ R≠0 := Complex.slitPlane_ne_zero (Or.inl hright)
  have hs : laplace R≠0 := (mul_ne_zero_iff.mp hpne).1
  have hr : radius A σ R≠0 := (mul_ne_zero_iff.mp hpne).2
  have hL : logFactor σ R+Complex.log (radius A σ R)=Complex.log (point A σ R) := by
    dsimp [logFactor]
    linear_combination -hlog
  symm
  calc
    _ = (laplace R*(FreePath.closedInfinity ell-FreePath.closedPrimitive ell (point A σ R))-
        ZeroTail.poleCoefficient ell/radius A σ R)/laplace R+Complex.log (point A σ R) := by
          rw [←hL]
          ring
    _ = FreePath.closedInfinity ell-K-FreePath.regularPrimitive ell (point A σ R) := by
      rw [hp]
      exact pole_log_algebra (laplace R) (radius A σ R) (ZeroTail.poleCoefficient ell)
        (Complex.log (point A σ R)) K (FreePath.regularPrimitive ell (point A σ R))
          (FreePath.closedInfinity ell) hs hr

end RWZ.LowFrequencyBranchFirst.Matched
