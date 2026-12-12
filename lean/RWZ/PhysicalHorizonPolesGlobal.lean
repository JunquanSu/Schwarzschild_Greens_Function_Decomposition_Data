import RWZ.PhysicalHorizonPoles
import RWZ.PhysicalFrobeniusPropagation

namespace RWZ
open Real Complex Filter MeasureTheory
open scoped Topology

/-- The actual c_N estimate and actual global residue identity in ONE
statement. Every finite real observer is covered; no source-radius or mass
restriction, recurrence premise, or desired estimate is left to the caller. -/
theorem physical_rw_global_h8 (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue (physicalRWCoeff L) N-(-1:ℂ)^N*(1/(2*π):ℂ)‖ ≤ K/sqrt (N:ℝ) ∧
      ∀ X : ℝ,
        MeromorphicAt (fun s => physicalRWCanonicalHorizon L s X) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalRWCanonicalHorizon L s X)
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue (physicalRWCoeff L) N*physicalRWCanonicalHorizon L ((N:ℂ)/2) X)) := by
  obtain ⟨K,hK,hb⟩ := physical_rw_source_h8 L
  refine ⟨K,hK,fun N hN => ⟨hb N hN,fun X => ⟨?_,?_⟩⟩⟩
  · exact canonical_horizon_meromorphic (physicalRWExpansion L) N (by omega) X
  · exact physical_rw_global_horizon_residue L N (by omega) X

theorem physical_zerilli_global_h8 (lam : ℝ) (hlam : 2 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue (physicalZerilliCoeff lam) N-(-1:ℂ)^N*(-1/(2*π):ℂ)‖ ≤ K/sqrt (N:ℝ) ∧
      ∀ X : ℝ,
        MeromorphicAt (fun s => physicalZerilliCanonicalHorizon lam hlam s X) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalZerilliCanonicalHorizon lam hlam s X)
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue (physicalZerilliCoeff lam) N*
            physicalZerilliCanonicalHorizon lam hlam ((N:ℂ)/2) X)) := by
  obtain ⟨K,hK,hb⟩ := physical_zerilli_source_h8 (show 0 < lam by linarith)
  refine ⟨K,hK,fun N hN => ⟨hb N hN,fun X => ⟨?_,?_⟩⟩⟩
  · exact canonical_horizon_meromorphic (physicalZerilliExpansion lam hlam) N (by omega) X
  · exact physical_zerilli_global_horizon_residue lam hlam N (by omega) X

theorem physical_rw_canonical_positive_nonzero (L : ℝ) (hL : 6 ≤ L)
    (s : ℝ) (hs : 0 < s) (hQ : potentialMass (physicalRW L) < s) (X : ℝ) :
    physicalRWCanonicalHorizon L (s:ℂ) X ≠ 0 := by
  have he := canonical_horizon_volterra (physicalRWExpansion L) (physical_rw_integrable hL) (s:ℂ)
    (by simpa using hs) (by simpa [Complex.norm_real,abs_of_pos hs] using hQ)
  change canonicalHorizon (physicalRWExpansion L) (s:ℂ) X ≠ 0
  rw [he]
  exact complex_horizon_positive_real_nonzero (physical_rw_integrable hL)
    (physical_rw_continuous L) (fun Y => (physical_rw_positive hL Y).le) s hs hQ X

theorem physical_zerilli_canonical_positive_nonzero (lam : ℝ) (hlam : 2 ≤ lam)
    (s : ℝ) (hs : 0 < s) (hQ : potentialMass (physicalZerilli lam) < s) (X : ℝ) :
    physicalZerilliCanonicalHorizon lam hlam (s:ℂ) X ≠ 0 := by
  have he := canonical_horizon_volterra (physicalZerilliExpansion lam hlam) (physical_zerilli_integrable hlam) (s:ℂ)
    (by simpa using hs) (by simpa [Complex.norm_real,abs_of_pos hs] using hQ)
  change canonicalHorizon (physicalZerilliExpansion lam hlam) (s:ℂ) X ≠ 0
  rw [he]
  exact complex_horizon_positive_real_nonzero (physical_zerilli_integrable hlam)
    (physical_zerilli_continuous hlam)
    (fun Y => (zerilli_positive hlam (exterior_z_mem Y).1 (exterior_z_mem Y).2).le) s hs hQ X

private theorem genuine_pole_from_residue {F : ℂ → ℂ} {N : ℕ} {r : ℂ}
    (hM : MeromorphicAt F (-(N:ℂ)/2)) (hr0 : r ≠ 0)
    (hr : Tendsto (fun s => (s+(N:ℂ)/2)*F s) (𝓝[≠] (-(N:ℂ)/2)) (𝓝 r)) :
    MeromorphicAt F (-(N:ℂ)/2) ∧ ∃ q : ℂ, q ≠ 0 ∧
      Tendsto (fun s => (s+(N:ℂ)/2)*F s) (𝓝[≠] (-(N:ℂ)/2)) (𝓝 q) ∧
      ¬AnalyticAt ℂ F (-(N:ℂ)/2) := by
  refine ⟨hM,r,hr0,hr,?_⟩
  intro hF
  have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (-(N:ℂ)/2)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := hid.add_const ((N:ℂ)/2)
  have hz : -(N:ℂ)/2+(N:ℂ)/2 = 0 := by ring
  rw [hz] at hp
  have hf : Tendsto F (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (F (-(N:ℂ)/2))) :=
    hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht := hp.mul hf
  simp only [zero_mul] at ht
  exact hr0 (tendsto_nhds_unique hr ht)

/-- One high-N threshold works at EVERY real observer X. Genuine nonzero
simple-residue limits are part of the conclusion, so assigned field values
cannot create the asserted poles. -/
theorem physical_rw_global_eventual_horizon_poles (L : ℝ) (hL : 6 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ,
      MeromorphicAt (fun s => physicalRWCanonicalHorizon L s X) (-(N:ℂ)/2) ∧
      ∃ r : ℂ, r ≠ 0 ∧
        Tendsto (fun s => (s+(N:ℂ)/2)*physicalRWCanonicalHorizon L s X)
          (𝓝[≠] (-(N:ℂ)/2)) (𝓝 r) ∧
        ¬AnalyticAt ℂ (fun s => physicalRWCanonicalHorizon L s X) (-(N:ℂ)/2) := by
  have htop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [physical_rw_source_residues_eventually_nonzero L,
    htop.eventually_gt_atTop (2*potentialMass (physicalRW L)),eventually_gt_atTop (0:ℕ)]
    with N hres hmass hN
  intro X
  have hH : physicalRWCanonicalHorizon L ((N:ℂ)/2) X ≠ 0 := by
    have hh := physical_rw_canonical_positive_nonzero L hL ((N:ℝ)/2) (by positivity) (by linarith) X
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using hh
  exact genuine_pole_from_residue (canonical_horizon_meromorphic (physicalRWExpansion L) N hN X)
    (mul_ne_zero hres hH) (physical_rw_global_horizon_residue L N hN X)

theorem physical_zerilli_global_eventual_horizon_poles (lam : ℝ) (hlam : 2 ≤ lam) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ,
      MeromorphicAt (fun s => physicalZerilliCanonicalHorizon lam hlam s X) (-(N:ℂ)/2) ∧
      ∃ r : ℂ, r ≠ 0 ∧
        Tendsto (fun s => (s+(N:ℂ)/2)*physicalZerilliCanonicalHorizon lam hlam s X)
          (𝓝[≠] (-(N:ℂ)/2)) (𝓝 r) ∧
        ¬AnalyticAt ℂ (fun s => physicalZerilliCanonicalHorizon lam hlam s X) (-(N:ℂ)/2) := by
  have hp : 0 < lam := by linarith
  have htop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [physical_zerilli_source_residues_eventually_nonzero hp,
    htop.eventually_gt_atTop (2*potentialMass (physicalZerilli lam)),eventually_gt_atTop (0:ℕ)]
    with N hres hmass hN
  intro X
  have hH : physicalZerilliCanonicalHorizon lam hlam ((N:ℂ)/2) X ≠ 0 := by
    have hh := physical_zerilli_canonical_positive_nonzero lam hlam ((N:ℝ)/2) (by positivity) (by linarith) X
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using hh
  exact genuine_pole_from_residue (canonical_horizon_meromorphic (physicalZerilliExpansion lam hlam) N hN X)
    (mul_ne_zero hres hH) (physical_zerilli_global_horizon_residue lam hlam N hN X)

end RWZ
