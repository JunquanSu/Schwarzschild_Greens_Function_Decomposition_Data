import RWZ.SpectralContourRefinementRightMixedGlobal
import RWZ.RightDirectNIAMixedIntegral

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- PIA ultraviolet L1 at every positive cutoff; no zero end is filled. -/
theorem actual_pia_positive_cutoff_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T a : ℝ} (hX : 0<X) (hY : 0<Y) (hT : T<X+Y) (ha : 0<a) :
    IntegrableOn (fun ν=>RightJost.piaCutDensity p ell ν X Y T) (Ioi a) := by
  have hi := RightJost.pia_high_integrable p ell hell hX hY hT
  have hm : IntegrableOn (fun ν=>RightJost.piaCutDensity p ell ν X Y T) (Icc a 1) :=
    ((RightJost.pia_density_continuous p ell hell hX hY T).mono
      (show Icc a (1:ℝ)⊆Ioi 0 from fun ν hν=>ha.trans_le hν.1)).integrableOn_compact isCompact_Icc
  apply (hm.union hi).mono_set
  intro ν hν
  by_cases hν1 : ν≤1
  · exact Or.inl ⟨hν.le,hν1⟩
  · exact Or.inr (not_le.mp hν1)

/-- Ordinary ultraviolet tails are taken at the SAME positive epsilon.
The rectangular indentation remains explicit and may not be discarded. -/
noncomputable def commonInfinite (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε : ℝ) : ℂ :=
  -(mixedOrigin p ell hell T X Y ε+I*((∫ν in Ioi ε,RightJost.piaCutDensity p ell ν X Y T)+
    (∫ν in Ioi ε,RightJost.niaDirectCutDensity p ell ν X Y T)))/(2*(Real.pi:ℂ))

/-- Both genuine ordinary tails, each separately L1 above epsilon,
converge to the explicit one-epsilon expression. -/
theorem actual_positive_cutoff_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T ε : ℝ} (hX : 0<X) (hY : 0<Y) (hd : |X-Y|<T) (hS : T<X+Y) (hε : 0<ε) :
    IntegrableOn (fun ν=>RightJost.piaCutDensity p ell ν X Y T) (Ioi ε) ∧
    IntegrableOn (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) (Ioi ε) ∧
    Tendsto (fun R : ℝ=>commonFinite p ell hell T X Y ε R)
      atTop (𝓝 (commonInfinite p ell hell T X Y ε)) := by
  have hP := actual_pia_positive_cutoff_integrable p ell hell hX hY hS hε
  have hT : -(X+Y)<T := by have hp:=abs_nonneg (X-Y);linarith
  have hN := RightJost.nia_direct_any_positive_cutoff_integrable p ell hell hX hY hT hε
  refine ⟨hP,hN,?_⟩
  have hp := intervalIntegral_tendsto_integral_Ioi ε hP tendsto_id
  have hn := RightJost.nia_direct_any_positive_cutoff_limit p ell hell hX hY hT hε
  exact ((((hp.add hn).const_mul I).const_add (mixedOrigin p ell hell T X Y ε)).neg).div_const _

end RWZ.SpectralContourRefinement.RightMixed
