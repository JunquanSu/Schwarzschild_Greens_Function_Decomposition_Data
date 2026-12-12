import RWZ.SpectralAxisBlockForms

namespace RWZ.SpectralAxisBlock
open Set Filter Complex Metric ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology

theorem LocalForm.neighborhood {f : ℂ→ℂ} {a β : ℂ} (hf : LocalForm f a β) :
    ∃ (H : ℂ→ℂ) (d : ℝ),0<d ∧ AnalyticOnNhd ℂ H (ball a d) ∧
      ∀k∈ball a d,k≠a→f k=H k+β*(k-a)⁻¹ := by
  obtain ⟨H,hH,hE⟩ := hf
  obtain ⟨r,hr,hA⟩ := hH.exists_ball_analyticOnNhd
  obtain ⟨u,hu,hU⟩ := Metric.mem_nhdsWithin_iff.mp hE
  refine ⟨H,min r u,lt_min hr hu,hA.mono (ball_subset_ball (min_le_left _ _)),?_⟩
  intro k hk hn
  exact hU ⟨(ball_subset_ball (min_le_right r u)) hk,hn⟩

/-- Both actual bank regular parts work on ONE derived neighborhood.
All frequency/source normalization and the common pole are conclusions. -/
theorem actual_common_neighborhood (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (T X Y : ℝ) :
    ∃ (β : ℂ) (Hp Hm : ℂ→ℂ) (d : ℝ),0<d ∧
      (v=darbouxGamma (multipoleL ell)→β=I*Complex.exp (-(v:ℂ)*(T:ℂ))*asResidueS p ell X Y) ∧
      (v≠darbouxGamma (multipoleL ell)→β=0) ∧
      AnalyticOnNhd ℂ Hp (ball (cutPoint v) d) ∧
      AnalyticOnNhd ℂ Hm (ball (cutPoint v) d) ∧
      (∀k∈ball (cutPoint v) d,k≠cutPoint v→integrand p ell hell 1 T X Y k=Hp k+β*(k-cutPoint v)⁻¹) ∧
      (∀k∈ball (cutPoint v) d,k≠cutPoint v→integrand p ell hell (-1) T X Y k=Hm k+β*(k-cutPoint v)⁻¹) := by
  obtain ⟨β,hAS,hn,hp,hm⟩ := actual_common_local_forms p ell hell hv T X Y
  obtain ⟨Hp,dp,hdp,hpA,hpE⟩ := hp.neighborhood
  obtain ⟨Hm,dm,hdm,hmA,hmE⟩ := hm.neighborhood
  refine ⟨β,Hp,Hm,min dp dm,lt_min hdp hdm,hAS,hn,
    hpA.mono (ball_subset_ball (min_le_left _ _)),
    hmA.mono (ball_subset_ball (min_le_right _ _)),?_,?_⟩
  · intro k hk hne
    exact hpE k ((ball_subset_ball (min_le_left dp dm)) hk) hne
  · intro k hk hne
    exact hmE k ((ball_subset_ball (min_le_right dp dm)) hk) hne

end RWZ.SpectralAxisBlock
