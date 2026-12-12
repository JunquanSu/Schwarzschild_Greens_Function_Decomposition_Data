import RWZ.RetardedInverseWeakCompactTest
import RWZ.RetardedInverseWeakFourier

/-! Direct compact smooth spacetime tests, without a tensor-density premise. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory GreenKernel
open scoped Topology ContDiff

noncomputable def laplaceTest (φ : ℝ×ℝ → ℂ) (s : ℂ) (X : ℝ) : ℂ :=
  ∫ T : ℝ, Complex.exp (s*(T:ℂ))*φ (T,X)

noncomputable def laplaceWeighted (φ : ℝ×ℝ → ℂ) (s : ℂ) (P : ℝ×ℝ) : ℂ :=
  Complex.exp (s*(P.1:ℂ))*φ P

theorem laplaceWeighted_continuous {φ : ℝ×ℝ → ℂ} (hφ : Continuous φ) (s : ℂ) :
    Continuous (laplaceWeighted φ s) := by unfold laplaceWeighted;fun_prop

theorem laplaceWeighted_compact {φ : ℝ×ℝ → ℂ} (hφc : HasCompactSupport φ) (s : ℂ) :
    HasCompactSupport (laplaceWeighted φ s) := hφc.mul_left

theorem laplaceWeighted_smooth {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (s : ℂ) :
    ContDiff ℝ ∞ (laplaceWeighted φ s) :=
  (Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp contDiff_fst))).mul hφ


/-- The transformed spatial test remains C_c² for EVERY complex s. -/
theorem laplaceTest_spatial {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (s : ℂ) :
    ContDiff ℝ 2 (laplaceTest φ s) ∧ HasCompactSupport (laplaceTest φ s) ∧
    deriv (laplaceTest φ s) = laplaceTest (partialTest φ (0,1)) s ∧
    deriv (deriv (laplaceTest φ s)) = laplaceTest (partialTest (partialTest φ (0,1)) (0,1)) s := by
  have h1 := partialTest_smooth hφ (0,1)
  have hc1 := partialTest_compact hφc (0,1)
  have h2 := partialTest_smooth h1 (0,1)
  have hc2 := partialTest_compact hc1 (0,1)
  exact compact_integral_C2 (laplaceWeighted φ s)
    (laplaceWeighted (partialTest φ (0,1)) s)
    (laplaceWeighted (partialTest (partialTest φ (0,1)) (0,1)) s)
    (laplaceWeighted_continuous hφ.continuous s) (laplaceWeighted_compact hφc s)
    (laplaceWeighted_continuous h1.continuous s) (laplaceWeighted_compact hc1 s)
    (laplaceWeighted_continuous h2.continuous s) (laplaceWeighted_compact hc2 s)
    (fun T X => (slice_spatial_hasDeriv hφ T X).const_mul (Complex.exp (s*(T:ℂ))))
    (fun T X => (slice_spatial_hasDeriv h1 T X).const_mul (Complex.exp (s*(T:ℂ))))

/-- Exact weighted time IBP: phi_TT transforms to s² f_s. -/
theorem laplaceTest_time_second {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (s : ℂ) (X : ℝ) :
    laplaceTest (partialTest (partialTest φ (1,0)) (1,0)) s X = s^2*laplaceTest φ s X := by
  let f : ℝ → ℂ := fun T => φ (T,X)
  have hf : ContDiff ℝ 2 f :=
    (contDiff_infty.mp (hφ.comp (contDiff_id.prodMk contDiff_const))) 2
  have hfc : HasCompactSupport f := compact_slice φ hφc X
  have he1 : deriv f = fun T => partialTest φ (1,0) (T,X) :=
    funext (fun T => (slice_temporal_hasDeriv hφ T X).deriv)
  have he2 : deriv (deriv f) = fun T => partialTest (partialTest φ (1,0)) (1,0) (T,X) := by
    rw [he1]
    exact funext (fun T => (slice_temporal_hasDeriv (partialTest_smooth hφ (1,0)) T X).deriv)
  have h1 := exponential_test_deriv s (hf.of_le (by norm_num)) hfc
  have h2 := exponential_test_deriv s (test_first f hf) hfc.deriv
  calc
    _ = ∫ T : ℝ, Complex.exp (s*(T:ℂ))*deriv (deriv f) T := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun T => congrArg (fun z : ℂ => Complex.exp (s*(T:ℂ))*z) (congrFun he2 T).symm)
    _ = -s*(∫ T : ℝ, Complex.exp (s*(T:ℂ))*deriv f T) := h2
    _ = _ := by rw [h1];dsimp [laplaceTest,f];ring

noncomputable def transformedWaveTest (Q : ℝ → ℂ) (φ : ℝ×ℝ → ℂ) (s : ℂ) (X : ℝ) : ℂ :=
  laplaceTest (partialTest (partialTest φ (1,0)) (1,0)) s X -
    laplaceTest (partialTest (partialTest φ (0,1)) (0,1)) s X + Q X*laplaceTest φ s X

/-- Direct general-spacetime-test frequency weak equation, with NEGATIVE
source for dT²-dX²+Q. Neither a weak-source nor causality premise occurs. -/
theorem actual_frequency_spacetime_weak (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0<s.re) {φ : ℝ×ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (Y : ℝ) :
    Integrable (fun X => upperPhysicalKernel p ell hell s hs X Y *
      transformedWaveTest (fun x => (physicalPotential p ell x : ℂ)) φ s X) ∧
    (∫ X, upperPhysicalKernel p ell hell s hs X Y *
      transformedWaveTest (fun x => (physicalPotential p ell x : ℂ)) φ s X) = -laplaceTest φ s Y := by
  have htest := laplaceTest_spatial hφ hφc s
  have hweak := actual_frequency_weak p ell hell s hs htest.1 htest.2.1 Y
  have he : (fun X => upperPhysicalKernel p ell hell s hs X Y *
      transformedWaveTest (fun x => (physicalPotential p ell x : ℂ)) φ s X) =
      (fun X => -(upperPhysicalKernel p ell hell s hs X Y *
        (deriv (deriv (laplaceTest φ s)) X - (s^2+(physicalPotential p ell X : ℂ))*laplaceTest φ s X))) := by
    funext X
    unfold transformedWaveTest
    rw [laplaceTest_time_second hφ hφc]
    rw [←congrFun htest.2.2.2 X]
    ring
  rw [he]
  exact ⟨hweak.1.neg,by rw [integral_neg,hweak.2]⟩


/-- Scalar spatial multipliers commute with the temporal transform. -/
theorem laplaceTest_spatial_mul (q : ℝ → ℂ) (φ : ℝ×ℝ → ℂ) (s : ℂ) (X : ℝ) :
    laplaceTest (fun P => q P.2*φ P) s X = q X*laplaceTest φ s X := by
  unfold laplaceTest
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun T => by ring)


end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.laplaceTest_spatial
