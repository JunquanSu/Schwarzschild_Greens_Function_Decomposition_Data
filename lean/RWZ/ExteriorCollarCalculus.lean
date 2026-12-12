import RWZ.ExteriorCollarSpaceShift

namespace RWZ.ExteriorCollar
open Set Filter Complex
open scoped Topology

/-- Extract a complex derivative from an ACTUAL one-sided real state.
This does not posit continuation of a solution outside its domain. -/
theorem complex_derivative_from_within {f : ℂ → ℂ} {a v b : ℂ} {t : ℝ}
    (hv : v ≠ 0) (ht : 0 ≤ t) (hf : DifferentiableAt ℂ f (a+v*(t:ℂ)))
    (hl : HasDerivWithinAt (fun u : ℝ => f (a+v*(u:ℂ))) b (Ici 0) t) :
    HasDerivAt f (b/v) (a+v*(t:ℂ)) := by
  have hg : HasDerivAt (fun w : ℂ => a+v*w) v (t:ℂ) := by
    simpa only [mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul v).const_add a
  have hc := (hf.hasDerivAt.comp (t:ℂ) hg).comp_ofReal
  have he := (uniqueDiffOn_Ici 0).eq ht hc.hasDerivWithinAt hl
  have hs : deriv f (a+v*(t:ℂ))*v = b := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) he
  have hh : deriv f (a+v*(t:ℂ)) = b/v := (eq_div_iff hv).mpr hs
  simpa only [hh] using hf.hasDerivAt

theorem complex_derivative_from_forward {f : ℂ → ℂ} {g : ℝ → ℂ}
    {a v b : ℂ} {t : ℝ} (hv : v ≠ 0) (ht : 0 ≤ t)
    (hf : DifferentiableAt ℂ f (a+v*(t:ℂ)))
    (he : EqOn (fun u : ℝ => f (a+v*(u:ℂ))) g (Ici 0)) (hg : HasDerivAt g b t) :
    HasDerivAt f (b/v) (a+v*(t:ℂ)) :=
  complex_derivative_from_within hv ht hf (hg.hasDerivWithinAt.congr_of_mem he ht)

/-- Both spatial rows follow from spatial analyticity and the actual
two-row ordered ray equation, using only a forward local segment. -/
theorem complex_second_from_forward {f : ℂ → ℂ} {g gp : ℝ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {a v c : ℂ} (ha : a ∈ U) (hv : v ≠ 0)
    (he : EqOn (fun u : ℝ => f (a+v*(u:ℂ))) g (Ici 0))
    (hg : ∀ t, HasDerivAt g (gp t) t) (hgp : HasDerivAt gp c 0) :
    HasDerivAt (deriv f) (c/v^2) a := by
  have hforward : ∀ t : ℝ, 0 ≤ t → a+v*(t:ℂ) ∈ U →
      deriv f (a+v*(t:ℂ)) = gp t/v := by
    intro t ht hpoint
    exact (complex_derivative_from_forward hv ht (hf _ hpoint).differentiableAt he (hg t)).deriv
  have hpoint : ∀ᶠ t : ℝ in 𝓝 0, a+v*(t:ℂ) ∈ U := by
    have hc : ContinuousAt (fun t : ℝ => a+v*(t:ℂ)) 0 := by fun_prop
    simpa only [Complex.ofReal_zero,mul_zero,add_zero] using
      hc.preimage_mem_nhds (hU.mem_nhds (by simpa using ha))
  have heq : (fun t : ℝ => deriv f (a+v*(t:ℂ))) =ᶠ[𝓝[Ici 0] 0] (fun t => gp t/v) := by
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds hpoint)] with t ht hp
    exact hforward t ht hp
  have hd := (hgp.div_const v).hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq (by simp)
  have hc := complex_derivative_from_within hv (le_refl 0)
    (by simpa using (hf.deriv a ha).differentiableAt) hd
  simpa only [Complex.ofReal_zero,mul_zero,add_zero,div_div,pow_two] using hc

end RWZ.ExteriorCollar
