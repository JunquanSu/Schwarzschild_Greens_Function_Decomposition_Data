import RWZ.DarbouxCompactAllUpper
import RWZ.RetardedInverseWeakCompactTest

/-! Arbitrary two-variable compact smooth spatial tests. No tensor-density
premise: the full mixed test is obtained by differentiating each actual slice. -/
namespace RWZ.DarbouxSpacetimeContact
open Set Filter MeasureTheory GreenKernel PhysicalCompactInverse
open RetardedInverseWeak
open scoped Topology ContDiff

noncomputable def dx (Φ : ℝ×ℝ → ℂ) : ℝ×ℝ → ℂ := partialTest Φ (1,0)
noncomputable def dy (Φ : ℝ×ℝ → ℂ) : ℝ×ℝ → ℂ := partialTest Φ (0,1)

/-- B_Y Phi, with B=-d_Y+S(Y). -/
noncomputable def sourceTest (S : ℝ → ℂ) (Φ : ℝ×ℝ → ℂ) (P : ℝ×ℝ) : ℂ :=
  -dy Φ P+S P.2*Φ P

/-- Parameter derivative of B_Y Phi; S(Y) is fixed under d_X. -/
noncomputable def sourceTestX (S : ℝ → ℂ) (Φ : ℝ×ℝ → ℂ) (P : ℝ×ℝ) : ℂ :=
  -dx (dy Φ) P+S P.2*dx Φ P

/-- Literal B_X B_Y test, including all four signs/coefficient placements. -/
noncomputable def mixedTest (S : ℝ → ℂ) (Φ : ℝ×ℝ → ℂ) (P : ℝ×ℝ) : ℂ :=
  dx (dy Φ) P-S P.2*dx Φ P-S P.1*dy Φ P+S P.1*S P.2*Φ P

theorem dx_smooth {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (dx Φ) :=
  partialTest_smooth hΦ _
theorem dy_smooth {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (dy Φ) :=
  partialTest_smooth hΦ _
theorem dx_compact {Φ : ℝ×ℝ → ℂ} (hΦ : HasCompactSupport Φ) : HasCompactSupport (dx Φ) :=
  partialTest_compact hΦ _
theorem dy_compact {Φ : ℝ×ℝ → ℂ} (hΦ : HasCompactSupport Φ) : HasCompactSupport (dy Φ) :=
  partialTest_compact hΦ _

theorem sourceTest_continuous {S : ℝ → ℂ} (hS : Continuous S)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) : Continuous (sourceTest S Φ) :=
  (dy_smooth hΦ).continuous.neg.add ((hS.comp continuous_snd).mul hΦ.continuous)
theorem sourceTest_compact (S : ℝ → ℂ) {Φ : ℝ×ℝ → ℂ} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (sourceTest S Φ) := by
  have hn : HasCompactSupport (fun P => -dy Φ P) := (dy_compact hΦ).neg'
  exact hn.add hΦ.mul_left

theorem sourceTestX_continuous {S : ℝ → ℂ} (hS : Continuous S)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) : Continuous (sourceTestX S Φ) :=
  (dx_smooth (dy_smooth hΦ)).continuous.neg.add
    ((hS.comp continuous_snd).mul (dx_smooth hΦ).continuous)
theorem sourceTestX_compact (S : ℝ → ℂ) {Φ : ℝ×ℝ → ℂ} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (sourceTestX S Φ) := by
  have hn : HasCompactSupport (fun P => -dx (dy Φ) P) := (dx_compact (dy_compact hΦ)).neg'
  exact hn.add (dx_compact hΦ).mul_left

/-- The parameter derivative is derived on every slice from the actual test. -/
theorem sourceTest_hasDeriv {S : ℝ → ℂ} {Φ : ℝ×ℝ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (z y : ℝ) :
    HasDerivAt (fun x => sourceTest S Φ (x,y)) (sourceTestX S Φ (z,y)) z := by
  exact (slice_temporal_hasDeriv (dy_smooth hΦ) z y).neg.add
    ((slice_temporal_hasDeriv hΦ z y).const_mul (S y))

theorem mixedTest_algebra (S : ℝ → ℂ) (Φ : ℝ×ℝ → ℂ) (P : ℝ×ℝ) :
    -sourceTestX S Φ P+S P.1*sourceTest S Φ P=mixedTest S Φ P := by
  dsimp [sourceTest,sourceTestX,mixedTest]
  ring

theorem mixedTest_continuous {S : ℝ → ℂ} (hS : Continuous S)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) : Continuous (mixedTest S Φ) := by
  have he : mixedTest S Φ=fun P => -sourceTestX S Φ P+S P.1*sourceTest S Φ P :=
    funext (fun P => (mixedTest_algebra S Φ P).symm)
  rw [he]
  exact (sourceTestX_continuous hS hΦ).neg.add
    ((hS.comp continuous_fst).mul (sourceTest_continuous hS hΦ))
theorem mixedTest_compact (S : ℝ → ℂ) {Φ : ℝ×ℝ → ℂ} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (mixedTest S Φ) := by
  have he : mixedTest S Φ=fun P => -sourceTestX S Φ P+S P.1*sourceTest S Φ P :=
    funext (fun P => (mixedTest_algebra S Φ P).symm)
  rw [he]
  exact (sourceTestX_compact S hΦ).neg'.add (sourceTest_compact S hΦ).mul_left

/-- Actual spatial source is C_c² for each parameter, without a density step. -/
theorem slice_C2 {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (z : ℝ) :
    ContDiff ℝ 2 (fun y => Φ (z,y)) :=
  by
  have h : ContDiff ℝ ∞ (fun y => Φ (z,y)) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  exact (contDiff_infty.mp h) 2
theorem slice_compact {Φ : ℝ×ℝ → ℂ} (hΦ : HasCompactSupport Φ) (z : ℝ) :
    HasCompactSupport (fun y => Φ (z,y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hΦ.isCompact.image continuous_snd)
  intro y hy
  exact ⟨(z,y),subset_tsupport Φ hy,rfl⟩

theorem adjoint_slice (S : ℝ → ℂ) {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (z : ℝ) :
    darbouxAdjointWave S (fun y => Φ (z,y))=fun y => sourceTest S Φ (z,y) := by
  funext y
  exact congrArg (fun d : ℂ => -d+S y*Φ (z,y)) (slice_spatial_hasDeriv hΦ z y).deriv

/-- Pullback to the spatial diagonal is compact; projections provide the cutoff. -/
theorem diagonal_compact {Φ : ℝ×ℝ → ℂ} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (fun X => Φ (X,X)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hΦ.isCompact.image continuous_fst)
  intro X hX
  exact ⟨(X,X),subset_tsupport Φ hX,rfl⟩

theorem diagonal_integrable {Φ : ℝ×ℝ → ℂ}
    (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) : Integrable (fun X => Φ (X,X)) :=
  (hΦ.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
    (diagonal_compact hΦc)

/-- Dictionary to ordinary real partial derivatives, for the literal final pairing. -/
theorem mixedTest_derivatives (S : ℝ → ℂ) {Φ : ℝ×ℝ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (P : ℝ×ℝ) :
    mixedTest S Φ P=
      deriv (fun x => deriv (fun y => Φ (x,y)) P.2) P.1-
        S P.2*deriv (fun x => Φ (x,P.2)) P.1-
        S P.1*deriv (fun y => Φ (P.1,y)) P.2+S P.1*S P.2*Φ P := by
  have hx : dx Φ P=deriv (fun x => Φ (x,P.2)) P.1 :=
    (slice_temporal_hasDeriv hΦ P.1 P.2).deriv.symm
  have hy : dy Φ P=deriv (fun y => Φ (P.1,y)) P.2 :=
    (slice_spatial_hasDeriv hΦ P.1 P.2).deriv.symm
  have hxy : dx (dy Φ) P=deriv (fun x => deriv (fun y => Φ (x,y)) P.2) P.1 := by
    have hd := (slice_temporal_hasDeriv (dy_smooth hΦ) P.1 P.2).deriv.symm
    have he : (fun x => dy Φ (x,P.2))=fun x => deriv (fun y => Φ (x,y)) P.2 :=
      funext (fun x => (slice_spatial_hasDeriv hΦ x P.2).deriv.symm)
    change dx (dy Φ) P=deriv (fun x => deriv (fun y => Φ (x,y)) P.2) P.1
    rw [←he]
    exact hd
  dsimp only [mixedTest]
  rw [hx,hy,hxy]

end RWZ.DarbouxSpacetimeContact
