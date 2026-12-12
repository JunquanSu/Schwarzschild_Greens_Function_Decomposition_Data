import RWZ.NegativeRadialEnergyFlux

namespace RWZ.NegativeRadialEnergy
open Set Filter Complex
open scoped Topology

/-- Positive weighted energy on the true negative radial interval. This
calculus lemma is consumed below with the constructed actual RW field. -/
theorem negative_interval_zero {v L : ℝ} (hv : 0<v) (hL : 0≤L) {h f : ℝ→ℂ}
    (hh : ∀r : ℝ,r<0→HasDerivAt h ((jacobian r:ℂ)*f r) r)
    (hf : ∀r : ℝ,r<0→HasDerivAt f ((jacobian r:ℂ)*((v^2+potential L r:ℝ):ℂ)*h r) r)
    (hb : Tendsto h atBot (𝓝 0)) (hfb : Tendsto f atBot (𝓝 0))
    (h0 : Tendsto h (𝓝[<] (0:ℝ)) (𝓝 0)) (hf0 : Tendsto f (𝓝[<] (0:ℝ)) (𝓝 0)) :
    ∀r : ℝ,r<0→h r=0 := by
  let J := current h f
  have hd (r : ℝ) (hr : r<0) := current_hasDeriv (hh r hr) (hf r hr)
  have hm : MonotoneOn J (Iio (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio 0)
    · intro r hr
      exact (hd r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hd r (show r∈Iio (0:ℝ) from interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hd r (show r∈Iio (0:ℝ) from interior_subset hr)).deriv]
      have hr0 : r<0 := show r∈Iio (0:ℝ) from interior_subset hr
      have hj := jacobian_positive hr0
      have hp := potential_positive hL hr0
      have hn := Complex.normSq_nonneg (h r)
      have hnf := Complex.normSq_nonneg (f r)
      positivity
  have hJb : Tendsto J atBot (𝓝 0) := current_tendsto_zero hb hfb
  have hJ0 : Tendsto J (𝓝[<] (0:ℝ)) (𝓝 0) := current_tendsto_zero h0 hf0
  have hz (r : ℝ) (hr : r<0) : J r=0 := by
    apply le_antisymm
    · apply ge_of_tendsto hJ0
      filter_upwards [self_mem_nhdsWithin,
        (show ∀ᶠy : ℝ in 𝓝 0,r<y from Ioi_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with y hy hy'
      exact hm hr hy (le_of_lt (show r<y from hy'))
    · apply le_of_tendsto hJb
      filter_upwards [eventually_lt_atBot r] with y hy
      exact hm (lt_trans hy hr) hr hy.le
  intro r hr
  have he : J =ᶠ[𝓝 r] (fun _=>(0:ℝ)) := by
    filter_upwards [Iio_mem_nhds hr] with y hy
    exact hz y hy
  have hder := (hd r hr).deriv
  rw [he.deriv_eq] at hder
  simp only [deriv_const] at hder
  have hj := jacobian_positive hr
  have hp := potential_positive hL hr
  have hn := Complex.normSq_nonneg (h r)
  have hnf := Complex.normSq_nonneg (f r)
  have hi : Complex.normSq (f r)+(v^2+potential L r)*Complex.normSq (h r)=0 := by
    exact (mul_eq_zero.mp hder.symm).resolve_left hj.ne'
  apply Complex.normSq_eq_zero.mp
  nlinarith [sq_pos_of_pos hv]

end RWZ.NegativeRadialEnergy
