import RWZ.QNMFirstCorrectionHorizonInteraction
import RWZ.QNMFirstCorrectionAsymptotic

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

noncomputable def horizonFirstMatrix (ell : ℕ) := -I • firstMatrix ell

theorem interaction_smul (c z0 d : ℂ) (q : ℝ→ℂ) (t : ℝ) :
    besselAffineFrameInteraction z0 d (fun u=>c*q u) t=
      c • besselAffineFrameInteraction z0 d q t := by
  rw [interaction_factor,interaction_factor,smul_smul]
  congr 1
  ring

theorem horizon_profile_integral_phase (ell : ℕ) (s : ℂ) (R δ : ℝ) :
    horizonProfileIntegral ell s R δ= -I • firstProfileIntegral ell s R δ := by
  have hfun : horizonFirstProfile ell s R=(fun t=> -I*firstProfile ell s R t) :=
    funext (horizon_first_profile_phase ell s R)
  unfold horizonProfileIntegral firstProfileIntegral
  rw [hfun]
  simp_rw [interaction_smul]
  exact intervalIntegral.integral_smul _ _

/-- Exact derived LEFT phase, with the same normalized actual Bessel
profile and whole-disk remainder. No independent left I1 unit is assumed. -/
theorem horizon_whole_disk_first_profile (ell : ℕ) {a δ : ℝ} (ha : 0≤a)
    (hδ : 0<δ) (hδ1 : δ≤1) (hδa : 8*(a+1)*δ≤1) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,besselAffineFrameDiskCutoff a≤R → 1/δ≤R →
      ∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖horizonProfileIntegral ell s R δ-(1/(sqrt R:ℂ)) • horizonFirstMatrix ell‖≤C/R := by
  obtain ⟨C,hC,hb⟩ := whole_disk_first_profile ell ha hδ hδ1 hδa
  refine ⟨C,hC,?_⟩
  intro R hR hRd s hs
  have he : horizonProfileIntegral ell s R δ-(1/(sqrt R:ℂ)) • horizonFirstMatrix ell=
      -I • (firstProfileIntegral ell s R δ-(1/(sqrt R:ℂ)) • firstMatrix ell) := by
    rw [horizon_profile_integral_phase]
    unfold horizonFirstMatrix
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
    apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [he]
  have hh := norm_smul_le (-I) (firstProfileIntegral ell s R δ-(1/(sqrt R:ℂ)) • firstMatrix ell)
  simp only [norm_neg,norm_I,one_mul] at hh
  exact hh.trans (hb R hR hRd s hs)

end RWZ.QNMFirstCorrection
