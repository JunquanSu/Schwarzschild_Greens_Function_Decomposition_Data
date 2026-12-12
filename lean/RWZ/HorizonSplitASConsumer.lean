import RWZ.HorizonSplitASConsumerFrequency

/-! Bounded actual horizon-split bridge. AS retains the full polar pole;
all-high NIA reflection residues cancel the direct residues on each genuine
bank. Low-N non-AS regularity and finite spectral contours are not claimed. -/
namespace RWZ.HorizonSplitASConsumer
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

theorem actual_AS_ready (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    NeBot (𝓝[rayDampingDomain σ] (waeAS ell)) ∧
    NeBot (𝓝[kBankDomain σ] (Complex.I*waeAS ell)) ∧
    (∀ᶠ s in 𝓝[rayDampingDomain σ] (waeAS ell),ContinuedUP.fullW p ell hell σ s≠0) ∧
    Tendsto (fun s : ℂ => (s-waeAS ell)*ContinuedUP.green p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (fullASResidue p ell X Y)) ∧
    Tendsto (fun s : ℂ => (s-waeAS ell)*ReflectedLowerContours.leftKernel p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell))
      (𝓝 (fullASResidue p ell X Y-directASResidue p ell hell X Y)) ∧
    Tendsto (fun k : ℂ => (k-Complex.I*waeAS ell)*
      ReflectedLowerContours.leftKernel p ell hell σ (-Complex.I*k) X Y)
      (𝓝[kBankDomain σ] (Complex.I*waeAS ell))
      (𝓝 (Complex.I*(fullASResidue p ell X Y-directASResidue p ell hell X Y))) := by
  refine ⟨?_,?_,as_eventually_W_nonzero p ell hell hσ,
    actual_AS_full_weighted_residue p ell hell hσ X Y,
    actual_AS_left_reflected_residue p ell hell hσ X Y,
    actual_AS_left_reflected_k_residue p ell hell hσ X Y⟩
  · simpa only [waeAS,Complex.ofReal_neg] using
      real_bank_nontrivial σ (-darbouxGamma (multipoleL ell)) hσ
  · simpa only [waeAS,Complex.ofReal_neg] using
      k_bank_real_nontrivial σ (-darbouxGamma (multipoleL ell)) hσ

end RWZ.HorizonSplitASConsumer
