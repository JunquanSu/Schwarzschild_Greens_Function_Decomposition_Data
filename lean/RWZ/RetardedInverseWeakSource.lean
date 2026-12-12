import RWZ.RetardedInverseWeakPairing

/-! The actual time PDE on ALL compact smooth spacetime tests.
No tensor-density, weak-source, integrability or causality premise. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory GreenKernel RetardedInverse
open scoped Topology ContDiff

noncomputable def waveTest (Q : ℝ → ℂ) (φ : ℝ×ℝ → ℂ) (P : ℝ×ℝ) : ℂ :=
  partialTest (partialTest φ (1,0)) (1,0) P -
    partialTest (partialTest φ (0,1)) (0,1) P + Q P.2*φ P

theorem waveTest_continuous {Q : ℝ → ℂ} (hQ : Continuous Q)
    {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) : Continuous (waveTest Q φ) :=
  ((partialTest_smooth (partialTest_smooth hφ (1,0)) (1,0)).continuous.sub
    (partialTest_smooth (partialTest_smooth hφ (0,1)) (0,1)).continuous).add
    ((hQ.comp continuous_snd).mul hφ.continuous)

theorem waveTest_compact (Q : ℝ → ℂ) {φ : ℝ×ℝ → ℂ}
    (hφc : HasCompactSupport φ) : HasCompactSupport (waveTest Q φ) :=
  ((partialTest_compact (partialTest_compact hφc (1,0)) (1,0)).add
    (partialTest_compact (partialTest_compact hφc (0,1)) (0,1)).neg').add hφc.mul_left

theorem laplaceTest_mean (c : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (Y : ℝ) :
    (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, laplaceTest φ (lineS c ξ) Y) = φ (0,Y) := by
  have hf : ContDiff ℝ 2 (fun T : ℝ => laplaceWeighted φ (c:ℂ) (T,Y)) :=
    (contDiff_infty.mp ((laplaceWeighted_smooth hφ (c:ℂ)).comp
      (contDiff_id.prodMk contDiff_const))) 2
  have hfc := compact_slice (laplaceWeighted φ (c:ℂ)) (laplaceWeighted_compact hφc _) Y
  simpa only [laplaceTest_as_angular,temporalAngular,laplaceWeighted,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] using angularFT_mean hf hfc

/-- Native full compact-smooth-spacetime weak PDE for the actual kernel.
The time operator has source -delta(T)delta(X-Y), with 1/(2pi) normalization.
Every absolute-integrability requirement is a conclusion of this chain. -/
theorem actual_time_weak_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => weakTimeKernel p ell hell c hc P.2 Y P.1 *
      waveTest (fun X => (physicalPotential p ell X:ℂ)) φ P) ∧
    (∫ P : ℝ×ℝ, weakTimeKernel p ell hell c hc P.2 Y P.1 *
      waveTest (fun X => (physicalPotential p ell X:ℂ)) φ P) = -φ (0,Y) := by
  let Q : ℝ → ℂ := fun X => (physicalPotential p ell X:ℂ)
  have hQ : Continuous Q := Complex.continuous_ofReal.comp (physical_potential_properties p ell hell).1
  let TT := partialTest (partialTest φ (1,0)) (1,0)
  let XX := partialTest (partialTest φ (0,1)) (0,1)
  have hTT := partialTest_smooth (partialTest_smooth hφ (1,0)) (1,0)
  have hcTT := partialTest_compact (partialTest_compact hφc (1,0)) (1,0)
  have hXX := partialTest_smooth (partialTest_smooth hφ (0,1)) (0,1)
  have hcXX := partialTest_compact (partialTest_compact hφc (0,1)) (0,1)
  have htT := actual_time_test_integrable p ell hell c hc Y hTT.continuous hcTT
  have htX := actual_time_test_integrable p ell hell c hc Y hXX.continuous hcXX
  have htQ := actual_time_test_integrable p ell hell c hc Y
    ((hQ.comp continuous_snd).mul hφ.continuous) hφc.mul_left
  have hpT := actual_time_pairing p ell hell c hc Y (fun _ => 1) continuous_const hTT hcTT
  have hpX := actual_time_pairing p ell hell c hc Y (fun _ => 1) continuous_const hXX hcXX
  have hpQ := actual_time_pairing p ell hell c hc Y Q hQ hφ hφc
  simp only [one_mul,mul_one] at hpT hpX
  have hsT := actual_kernel_test_spectral_integrable p ell hell c hc Y
    (fun _ => 1) continuous_const hTT hcTT
  have hsX := actual_kernel_test_spectral_integrable p ell hell c hc Y
    (fun _ => 1) continuous_const hXX hcXX
  have hsQ := actual_kernel_test_spectral_integrable p ell hell c hc Y Q hQ hφ hφc
  simp only [mul_one] at hsT hsX
  have hsplit : (∫ ξ : ℝ, ∫ X : ℝ, lineKernel p ell hell c hc ξ X Y*laplaceTest TT (lineS c ξ) X) -
      (∫ ξ : ℝ, ∫ X : ℝ, lineKernel p ell hell c hc ξ X Y*laplaceTest XX (lineS c ξ) X) +
      (∫ ξ : ℝ, ∫ X : ℝ, lineKernel p ell hell c hc ξ X Y*Q X*laplaceTest φ (lineS c ξ) X) =
      (∫ ξ : ℝ, ∫ X : ℝ, lineKernel p ell hell c hc ξ X Y*transformedWaveTest Q φ (lineS c ξ) X) := by
    have ha := integral_integral_add (hsT.sub hsX) hsQ
    have hb := integral_integral_sub hsT hsX
    simp only [Pi.sub_apply,Pi.add_apply,Prod.fst,Prod.snd] at ha hb
    rw [←hb,←ha]
    apply integral_congr_ae
    filter_upwards [] with ξ
    apply integral_congr_ae
    filter_upwards [] with X
    dsimp [transformedWaveTest,TT,XX]
    ring
  have hfreq (ξ : ℝ) : (∫ X : ℝ, lineKernel p ell hell c hc ξ X Y*
      transformedWaveTest Q φ (lineS c ξ) X) = -laplaceTest φ (lineS c ξ) Y := by
    exact (actual_frequency_spacetime_weak p ell hell (lineS c ξ)
      (by simpa only [lineS_re] using hc) hφ hφc Y).2
  refine ⟨actual_time_test_integrable p ell hell c hc Y (waveTest_continuous hQ hφ)
    (waveTest_compact Q hφc),?_⟩
  calc
    _ = (∫ P : ℝ×ℝ, weakTimeKernel p ell hell c hc P.2 Y P.1*TT P) -
        (∫ P : ℝ×ℝ, weakTimeKernel p ell hell c hc P.2 Y P.1*XX P) +
        (∫ P : ℝ×ℝ, weakTimeKernel p ell hell c hc P.2 Y P.1*(Q P.2*φ P)) := by
      simp_rw [waveTest,mul_add,mul_sub]
      have ha := integral_add (htT.sub htX) htQ
      have hb := integral_sub htT htX
      simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] at ha hb
      simpa only [Q,TT,XX] using ha.trans (congrArg (fun z : ℂ => z +
        ∫ P : ℝ×ℝ, weakTimeKernel p ell hell c hc P.2 Y P.1*(Q P.2*φ P)) hb)
    _ = (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, ∫ X : ℝ,
        lineKernel p ell hell c hc ξ X Y*transformedWaveTest Q φ (lineS c ξ) X) := by
      rw [hpT,hpX,hpQ,←hsplit]
      ring
    _ = (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, -laplaceTest φ (lineS c ξ) Y) := by
      congr 1
      exact integral_congr_ae (Eventually.of_forall hfreq)
    _ = -φ (0,Y) := by rw [integral_neg,mul_neg,laplaceTest_mean c hφ hφc Y]

theorem partial_second_temporal {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (T X : ℝ) :
    partialTest (partialTest φ (1,0)) (1,0) (T,X) =
      deriv (deriv (fun t : ℝ => φ (t,X))) T := by
  have he : deriv (fun t : ℝ => φ (t,X)) = fun t => partialTest φ (1,0) (t,X) :=
    funext (fun t => (slice_temporal_hasDeriv hφ t X).deriv)
  rw [he]
  exact (slice_temporal_hasDeriv (partialTest_smooth hφ (1,0)) T X).deriv.symm

theorem partial_second_spatial {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (T X : ℝ) :
    partialTest (partialTest φ (0,1)) (0,1) (T,X) =
      deriv (deriv (fun x : ℝ => φ (T,x))) X := by
  have he : deriv (fun x : ℝ => φ (T,x)) = fun x => partialTest φ (0,1) (T,x) :=
    funext (fun x => (slice_spatial_hasDeriv hφ T x).deriv)
  rw [he]
  exact (slice_spatial_hasDeriv (partialTest_smooth hφ (0,1)) T X).deriv.symm

/-- Literal ordinary partial-derivative final type. All inputs are physical
domain or compact smooth source-space conditions. -/
theorem actual_time_weak_source_derivatives (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) (φ : ℝ×ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => weakTimeKernel p ell hell c hc P.2 Y P.1 *
      (deriv (deriv (fun t : ℝ => φ (t,P.2))) P.1 -
        deriv (deriv (fun x : ℝ => φ (P.1,x))) P.2 +
          (physicalPotential p ell P.2:ℂ)*φ P)) ∧
    (∫ P : ℝ×ℝ, weakTimeKernel p ell hell c hc P.2 Y P.1 *
      (deriv (deriv (fun t : ℝ => φ (t,P.2))) P.1 -
        deriv (deriv (fun x : ℝ => φ (P.1,x))) P.2 +
          (physicalPotential p ell P.2:ℂ)*φ P)) = -φ (0,Y) := by
  simpa only [waveTest,partial_second_temporal hφ,partial_second_spatial hφ] using
    actual_time_weak_source p ell hell c hc Y hφ hφc

end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.actual_time_weak_source
#print axioms RWZ.RetardedInverseWeak.actual_time_weak_source_derivatives
