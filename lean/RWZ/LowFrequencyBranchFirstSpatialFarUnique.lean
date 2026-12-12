import RWZ.LowFrequencyBranchFirstSpatialFarReal

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology

/-- Tail uniqueness for actual two-row zero-energy states. It is used
below with the constructed series and the frozen canonical staticUP;
neither state may be replaced by an assigned asymptotic value. -/
theorem decaying_tail_unique {a : ℝ} {q f fp g gp : ℝ → ℂ}
    (hf : ∀ x ∈ Ioi a, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Ioi a, HasDerivAt fp (q x*f x) x)
    (hg : ∀ x ∈ Ioi a, HasDerivAt g (gp x) x)
    (hgp : ∀ x ∈ Ioi a, HasDerivAt gp (q x*g x) x)
    (hu : Tendsto f atTop (𝓝 0)) (hup : Tendsto fp atTop (𝓝 0))
    (hv : Tendsto g atTop (𝓝 0)) (hvp : Tendsto gp atTop (𝓝 0))
    (hn : ∀ x ∈ Ioi a, g x ≠ 0)
    (hratio : Tendsto (fun x => f x/g x) atTop (𝓝 1)) :
    ∀ x ∈ Ioi a, f x=g x ∧ fp x=gp x := by
  let W := fun x => f x*gp x-fp x*g x
  have hWd (x : ℝ) (hx : x ∈ Ioi a) : HasDerivAt W 0 x := by
    convert ((hf x hx).mul (hgp x hx)).sub ((hfp x hx).mul (hg x hx)) using 1
    ring
  obtain ⟨c,hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi a).isPreconnected
    (fun x hx => (hWd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hWd x hx).deriv)
  have hWlim : Tendsto W atTop (𝓝 0) := by
    simpa only [zero_mul,sub_zero] using (hu.mul hvp).sub (hup.mul hv)
  have hc0 : c=0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop a] with x hx
      exact (hc x hx).symm)) hWlim
  have hW (x : ℝ) (hx : x ∈ Ioi a) : W x=0 := (hc x hx).trans hc0
  have hd (x : ℝ) (hx : x ∈ Ioi a) : HasDerivAt (fun y => f y/g y) 0 x := by
    apply ((hf x hx).div (hg x hx) (hn x hx)).congr_deriv
    apply (div_eq_zero_iff).mpr
    left
    have hw := hW x hx
    dsimp [W] at hw
    linear_combination -hw
  obtain ⟨d,hdc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi a).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  have hd1 : d=1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop a] with x hx
      exact (hdc x hx).symm)) hratio
  intro x hx
  have he : f x=g x := by
    have hh := (hdc x hx).trans hd1
    simpa only [one_mul] using (div_eq_iff (hn x hx)).mp hh
  refine ⟨he,?_⟩
  apply mul_right_cancel₀ (hn x hx)
  have hw := hW x hx
  dsimp [W] at hw
  rw [he] at hw
  linear_combination -hw

end RWZ.LowFrequencyBranchFirst.SpatialFar
