import RWZ.HorizonSplitASConsumerHighGerm

namespace RWZ.HorizonSplitASConsumer
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

noncomputable def latticeS (N : ℕ) : ℂ := -((N:ℂ)/2)

theorem actual_high_full_weighted_zero (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ,0<R0 ∧ ∀ R : ℝ,R0≤R → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ X Y : ℝ,
      Tendsto (fun s : ℂ => (s+(R:ℂ))*ContinuedUP.green p ell hell σ s X Y)
        (𝓝[rayDampingDomain σ] (-(R:ℂ))) (𝓝 0) := by
  obtain ⟨R0,hR0,hb⟩ := NIABankLimits.actual_full_bank_limits p ell hell
  refine ⟨R0,hR0,?_⟩
  intro R hR σ hσ X Y
  have hf := ((hb R hR X Y).1 σ hσ).2
  simpa only [sub_neg_eq_add] using
    weighted_of_finite_limit (tendsto_id.mono_left nhdsWithin_le_nhds) hf

/-- Automatic natural cutoff. At every high horizon lattice point the
ACTUAL full bank weighted residue is zero, while the ACTUAL coefficient
reflection has minus the direct residue. No all-low-N claim is made. -/
theorem actual_high_lattice_residues (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ N0 : ℕ,0<N0 ∧ removableASIndex ell<N0 ∧
    ∀ N : ℕ,N0≤N → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ X Y : ℝ,
      NeBot (𝓝[rayDampingDomain σ] (latticeS N)) ∧
      AnalyticAt ℂ (regularizedW p ell hell ((N:ℝ)/2) σ) (latticeS N) ∧
      regularizedW p ell hell ((N:ℝ)/2) σ (latticeS N)≠0 ∧
      (∀ᶠ s in 𝓝[rayDampingDomain σ] (latticeS N),ContinuedUP.fullW p ell hell σ s≠0) ∧
      Tendsto (fun s : ℂ => (s-latticeS N)*ContinuedUP.green p ell hell σ s X Y)
        (𝓝[rayDampingDomain σ] (latticeS N)) (𝓝 0) ∧
      Tendsto (fun s : ℂ => (s-latticeS N)*ReflectedLowerContours.leftKernel p ell hell σ s X Y)
        (𝓝[rayDampingDomain σ] (latticeS N))
        (𝓝 (-horizonDirectResidue (horizonArcExpansion p ell hell) N X Y)) := by
  obtain ⟨Rg,hRg,hg⟩ := actual_high_bank_guards p ell hell
  obtain ⟨Rf,hRf,hf⟩ := actual_high_full_weighted_zero p ell hell
  obtain ⟨n0,hn0⟩ := exists_nat_gt (2*max Rg Rf)
  refine ⟨max n0 (removableASIndex ell+1),by omega,by omega,?_⟩
  intro N hN σ hσ X Y
  have hn : (n0:ℝ)≤(N:ℝ) := by exact_mod_cast ((le_max_left _ _).trans hN)
  have hRg' : Rg≤(N:ℝ)/2 := by linarith [le_max_left Rg Rf]
  have hRf' : Rf≤(N:ℝ)/2 := by linarith [le_max_right Rg Rf]
  have hNp : 0<N := by omega
  have hc : -((((N:ℝ)/2):ℝ):ℂ)=latticeS N := by simp [latticeS]
  have hb := hg ((N:ℝ)/2) hRg' σ hσ
  rw [hc] at hb
  have hz : (latticeS N).re<0 := by
    rw [←hc]
    simp only [Complex.neg_re,Complex.ofReal_re]
    linarith [hRg.trans_le hRg']
  have hfull : Tendsto (fun s : ℂ => (s-latticeS N)*ContinuedUP.green p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (latticeS N)) (𝓝 0) := by
    simpa only [←hc,sub_neg_eq_add] using hf ((N:ℝ)/2) hRf' σ hσ X Y
  have hd : Tendsto (fun s : ℂ => (s-latticeS N)*
      horizonDirectSplit (horizonArcExpansion p ell hell) s X Y)
      (𝓝[rayDampingDomain σ] (latticeS N))
      (𝓝 (horizonDirectResidue (horizonArcExpansion p ell hell) N X Y)) := by
    have ht := horizon_direct_nia_residue (horizonArcExpansion p ell hell) N hNp X Y
    have ht' : Tendsto (fun s : ℂ => (s-latticeS N)*
        horizonDirectSplit (horizonArcExpansion p ell hell) s X Y)
        (𝓝[≠] (latticeS N))
        (𝓝 (horizonDirectResidue (horizonArcExpansion p ell hell) N X Y)) := by
      simpa only [latticeS,neg_div,sub_neg_eq_add] using ht
    apply ht'.mono_left
    simpa only [Complex.ofReal_neg,hc] using real_bank_le_punctured σ (-((N:ℝ)/2))
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hfull,?_⟩
  simpa only [zero_sub] using reflected_weighted_of_limits p ell hell σ hz hb.2.2.2 X Y hfull hd

end RWZ.HorizonSplitASConsumer
