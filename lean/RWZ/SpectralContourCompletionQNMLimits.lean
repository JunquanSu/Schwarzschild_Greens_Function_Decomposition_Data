import RWZ.SpectralContourCompletionQNMSource
import RWZ.SpectralContourCompletionResidueLimitValue
import RWZ.PolarQNMPairedConjugate
import RWZ.PhysicalQNMPairedPhysical

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros
open scoped Topology Interval BigOperators ComplexConjugate

/-- A wrapper around the two already proved ACTUAL s-source residues.
This does not construct or assign a replacement physical solution. -/
noncomputable def actualQNMSourceS (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (X Y : ℝ) : ℂ :=
  Parity.rec (PhysicalQNMExcitation.residueValue ell hell n X Y)
    (QNMParityTransfer.zResidue ell hell n X Y) p

theorem actual_both_QNM_k_limits (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) {C : ℝ} (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-kPole ell hell n)*ContinuedUP.green p ell hell 1 (-I*k) X Y)
      (𝓝[≠] (kPole ell hell n)) (𝓝 (I*actualQNMSourceS p ell hell n X Y)) ∧
    Tendsto (fun k : ℂ => (k-I*conj (sPole ell hell n))*ContinuedUP.green p ell hell (-1) (-I*k) X Y)
      (𝓝[≠] (I*conj (sPole ell hell n))) (𝓝 (I*conj (actualQNMSourceS p ell hell n X Y))) := by
  have hp : Tendsto (fun s : ℂ => (s-sPole ell hell n)*ContinuedUP.green p ell hell 1 s X Y)
      (𝓝[≠] (sPole ell hell n)) (𝓝 (actualQNMSourceS p ell hell n X Y)) := by
    cases p with
    | axial => simpa only [actualQNMSourceS] using
        PhysicalQNMExcitation.selected_green_s_residue ell hell n hf X Y
    | polar => simpa only [actualQNMSourceS] using
        QNMParityTransfer.selected_z_s_residue ell hell n hf X Y
  have hm : Tendsto (fun s : ℂ => (s-conj (sPole ell hell n))*ContinuedUP.green p ell hell (-1) s X Y)
      (𝓝[≠] (conj (sPole ell hell n))) (𝓝 (conj (actualQNMSourceS p ell hell n X Y))) := by
    cases p with
    | axial => simpa only [actualQNMSourceS] using
        PhysicalQNMPaired.actual_opposite_residue ell hell n hf X Y
    | polar => simpa only [actualQNMSourceS] using
        PolarQNMPaired.actual_opposite_residue ell hell n hf X Y
  constructor
  · exact horizon_residue_s_to_k
      (fun s => ContinuedUP.green p ell hell 1 s X Y)
      (sPole ell hell n) (actualQNMSourceS p ell hell n X Y) hp
  · exact horizon_residue_s_to_k
      (fun s => ContinuedUP.green p ell hell (-1) s X Y)
      (conj (sPole ell hell n)) (conj (actualQNMSourceS p ell hell n X Y)) hm

/-- Actual Fourier weighting of a true punctured k-source residue on
either strict physical bank. The exact bank overlap is local and derived. -/
theorem actual_weighted_k_pole_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a r : ℂ}
    (ha : 0<σ*a.re)
    (hlim : Tendsto (fun k : ℂ => (k-a)*ContinuedUP.green p ell hell σ (-I*k) X Y)
      (𝓝[≠] a) (𝓝 r)) :
    Tendsto (fun k : ℂ => (k-a)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y k)
      (𝓝[≠] a) (𝓝 (Complex.exp (-I*a*(T:ℂ))*r)) := by
  have hphase : Tendsto (fun k : ℂ => Complex.exp (-I*k*(T:ℂ))) (𝓝[≠] a)
      (𝓝 (Complex.exp (-I*a*(T:ℂ)))) :=
    (by fun_prop : ContinuousAt (fun k : ℂ => Complex.exp (-I*k*(T:ℂ))) a).tendsto.mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ k in 𝓝[≠] a,0<σ*k.re := nhdsWithin_le_nhds
    ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).mem_nhds ha)
  apply (hphase.mul hlim).congr'
  filter_upwards [hb] with k hk
  unfold ActualFiniteSpectralContour.integrand
  rw [bank_kernel_ordinary p ell hell hσ (k_side_frequency (show k∈kSide σ from hk)) X Y]
  ring

/-- Any actual finite-plan coefficient at either pole is the genuine
weighted source coefficient supplied by the already proved k limit. -/
theorem actual_coefficient_of_k_limit {ell : ℕ} {hell : 2≤ell} {c σ : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ)
    {a r : ℂ} (ha : a∈P.F) (hs : 0<σ*a.re)
    (hlim : Tendsto (fun k : ℂ => (k-a)*ContinuedUP.green p ell hell σ (-I*k) X Y)
      (𝓝[≠] a) (𝓝 r)) :
    ordinaryCoefficient P p σ hσ T X Y a=Complex.exp (-I*a*(T:ℂ))*r :=
  clearing_residue_of_punctured_limit (actual_ordinary_order_spec P p hσ T X Y ha hs).1
    (actual_weighted_k_pole_limit p ell hell hσ T X Y hs hlim)

end RWZ.SpectralContourCompletion
