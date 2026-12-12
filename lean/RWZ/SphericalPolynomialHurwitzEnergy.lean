import RWZ.GreenKernelVolterraEnergy

namespace RWZ.SphericalPolynomialHurwitz
open Set Filter Complex GreenKernel.Volt
open scoped Topology

/-- Pointwise current differentiation needs the ODE only at this point. -/
theorem current_hasDerivAt {s : ℂ} (hs0 : s ≠ 0) {V : ℝ → ℝ}
    {f fp : ℝ → ℂ} {x : ℝ} (hf : HasDerivAt f (fp x) x)
    (hfp : HasDerivAt fp ((s^2+(V x:ℂ))*f x) x) :
    HasDerivAt (energyCurrent s f fp)
      (s⁻¹.re*Complex.normSq (fp x)+(s.re+V x*s⁻¹.re)*Complex.normSq (f x)) x := by
  have hc : HasDerivAt (fun t => starRingEnd ℂ (f t)) (starRingEnd ℂ (fp x)) x :=
    (Complex.conjCLE:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x hf
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hc.mul hfp).div_const s)
  convert hd using 1
  exact (energy_algebra hs0 (f x) (fp x) (V x)).symm

/-- Half-line Dirichlet uniqueness for positive potentials, with no
integrability hypothesis and no extension of the ODE to the left. -/
theorem half_line_dirichlet_zero {s : ℂ} (hs : 0<s.re) {a : ℝ}
    {V : ℝ → ℝ} (hV : ∀ x∈Ici a,0≤V x) {f fp : ℝ → ℂ}
    (hf : ∀ x∈Ici a,HasDerivAt f (fp x) x)
    (hfp : ∀ x∈Ici a,HasDerivAt fp ((s^2+(V x:ℂ))*f x) x)
    (ha : f a=0) (ht : Tendsto f atTop (𝓝 0))
    (hpt : Tendsto fp atTop (𝓝 0)) :
    ∀ x∈Ici a,f x=0 := by
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hi : 0<s⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hs (Complex.normSq_pos.mpr hs0)
  let J := energyCurrent s f fp
  have hd (x : ℝ) (hx : x∈Ici a) := current_hasDerivAt hs0 (hf x hx) (hfp x hx)
  have hm : MonotoneOn J (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      have hp := hV x (interior_subset hx)
      have hn := Complex.normSq_nonneg (f x)
      have hnp := Complex.normSq_nonneg (fp x)
      positivity
  have hJa : J a=0 := by simp [J,energyCurrent,ha]
  have hJt : Tendsto J atTop (𝓝 0) := energy_tendsto_zero ht hpt
  have hzero (x : ℝ) (hx : x∈Ici a) : J x=0 := by
    apply le_antisymm
    · apply ge_of_tendsto hJt
      filter_upwards [eventually_ge_atTop x] with y hy
      exact hm hx (le_trans hx hy) hy
    · rw [←hJa]
      exact hm (show a∈Ici a from le_refl a) hx hx
  intro x hx
  rcases eq_or_lt_of_le (show a≤x from hx) with he|hlt
  · simpa [←he] using ha
  · have he : J =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hlt] with y hy
      exact hzero y (show a≤y from le_of_lt (show a<y from hy))
    have hz := (hd x hx).deriv
    rw [he.deriv_eq] at hz
    simp only [deriv_const] at hz
    have hn := Complex.normSq_nonneg (f x)
    have hnp : 0≤s⁻¹.re*Complex.normSq (fp x) :=
      mul_nonneg hi.le (Complex.normSq_nonneg _)
    have hv : 0≤(V x*s⁻¹.re)*Complex.normSq (f x) :=
      mul_nonneg (mul_nonneg (hV x hx) hi.le) hn
    apply Complex.normSq_eq_zero.mp
    nlinarith

end RWZ.SphericalPolynomialHurwitz
