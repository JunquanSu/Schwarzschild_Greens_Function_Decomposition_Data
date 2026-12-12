import RWZ.LowFrequencyBranchFirstClosedInfinity

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory
open scoped Topology

/-- The literal ordinary closed-forcing tail on BOTH actual radial
curves is evaluated by one shared primitive at infinity and its actual
lower endpoint. The factor s=-nu and full curve tangent are retained. -/
theorem actual_closed_forcing_tail_formula (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ U : ℝ,0≤U ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ T : ℝ,U≤T →
      IntegrableOn (forcingDensity ell ν A σ) (Ioi T) ∧
        (∫ u : ℝ in Ioi T,forcingDensity ell ν A σ u)=
          -(ν:ℂ)*(closedInfinity ell-closedPrimitive ell
            (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ T))) := by
  obtain ⟨U,hU,hcurve⟩ := actual_scaled_curve_right A hA
  refine ⟨U,hU,?_⟩
  filter_upwards [actual_forcing_tail_integrable ell hell hA hσ (show (0:ℝ)≤0 by norm_num),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with ν hi hν
  intro T hT
  have hint := (hi T (hU.trans hT)).2
  have hd (u : ℝ) (hu : u∈Ici T) :
      HasDerivAt (scaledClosedPrimitive ell ν A σ) (forcingDensity ell ν A σ u) u :=
    actual_scaled_primitive_derivative ell hA (hcurve σ hσ ν hν u (hT.trans hu))
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint (actual_scaled_primitive_limit ell hA hσ hν)
  refine ⟨hint,?_⟩
  rw [he]
  dsimp [scaledClosedPrimitive]
  ring

end RWZ.LowFrequencyBranchFirst.FreePath
