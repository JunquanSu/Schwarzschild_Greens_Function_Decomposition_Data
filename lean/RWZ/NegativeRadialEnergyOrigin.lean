import RWZ.NegativeRadialEnergyActual
import RWZ.OriginFrobeniusState

namespace RWZ.NegativeRadialEnergy
open Set Filter Complex
open scoped Topology

/-- Both actual regular-origin state rows tend to zero on the negative
real approach. The normalization constants are the proved 1 and -3. -/
theorem actual_regular_endpoint_rows (L : ℝ) (ν : ℂ) :
    Tendsto (fun r : ℝ=>originRegularPhysical L ν (r:ℂ)) (𝓝[<] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun r : ℝ=>originRegularXState L ν (r:ℂ)) (𝓝[<] (0:ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[<] (0:ℝ)) (𝓝 (0:ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[<] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hr,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r h
    exact Complex.ofReal_ne_zero.mpr (ne_of_lt (show r<0 from h))
  constructor
  · have hh := ((origin_regular_value_unit L ν).comp hp).mul (hr.pow 3)
    simp only [zero_pow (by decide : (3:ℕ)≠0),mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with r h
    exact div_mul_cancel₀ _ (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (ne_of_lt (show r<0 from h))))
  · have hh := ((origin_regular_x_row_unit L ν).comp hp).mul hr
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with r h
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_lt (show r<0 from h)))

/-- Actual negative-infinity-normalized RW solution is never the regular
origin line. The comparison is an excluded conclusion, not a premise. -/
theorem actual_not_regular_origin {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    ¬∃a : ℂ,
      ((value L N) =ᶠ[𝓝[<] (0:ℝ)] (fun r : ℝ=>a*originRegularPhysical L ((N:ℂ)/2) (r:ℂ))) ∧
      ((first L N) =ᶠ[𝓝[<] (0:ℝ)] (fun r : ℝ=>a*originRegularXState L ((N:ℂ)/2) (r:ℂ))) := by
  rintro ⟨a,hv,hf⟩
  have hr := actual_regular_endpoint_rows L ((N:ℂ)/2)
  apply actual_cannot_vanish_origin hL hN
  exact ⟨by simpa only [mul_zero] using (hr.1.const_mul a).congr' hv.symm,
    by simpa only [mul_zero] using (hr.2.const_mul a).congr' hf.symm⟩

end RWZ.NegativeRadialEnergy
