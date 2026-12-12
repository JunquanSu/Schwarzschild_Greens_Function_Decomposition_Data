import RWZ.RetardedInverseWeakUniform
import RWZ.RetardedInverseWeakSpacetime
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual product integrability behind the weak-time pairing. Separate
actual frequency/spatial continuity gives joint measurability; the derived
uniform Lorentz majorant gives Fubini without a desired-integrability premise. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory GreenKernel RetardedInverse
open scoped Topology

theorem line_remainder_spatial_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (ξ Y : ℝ) :
    Continuous (fun X => lineRemainder p ell hell c hc X Y ξ) := by
  let s := lineS c ξ
  have hs : 0<s.re := by simpa only [s,lineS_re] using hc
  have hs0 : s≠0 := by intro he;simp [he] at hs
  have hVi := (physical_potential_properties p ell hell).2.1
  have hVc := (physical_potential_properties p ell hell).1
  have hH : Continuous (complexHorizonIN (physicalPotential p ell) s) :=
    (Volt.inClassical hs.le hs0 hVi hVc).regularity.continuous
  have hU : Continuous (complexHorizonIN (reflectedPotential (physicalPotential p ell)) s) :=
    (Volt.inClassical hs.le hs0 (reflectedPotential_integrable hVi) (hVc.comp continuous_neg)).regularity.continuous
  have hk : Continuous (fun X => lineKernel p ell hell c hc ξ X Y) := by
    have he : (fun X => lineKernel p ell hell c hc ξ X Y) =
        (fun X => complexHorizonIN (physicalPotential p ell) s (min X Y)*
          complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-(max X Y)) / lineW p ell c ξ) := rfl
    rw [he]
    exact ((hH.comp (continuous_id.min continuous_const)).mul
      (hU.comp (continuous_id.max continuous_const).neg)).div_const _

  have hf : Continuous (fun X => freeKernel (Complex.I*lineS c ξ) X Y) := by
    unfold freeKernel
    fun_prop
  unfold lineRemainder
  exact hk.sub hf

/-- Joint measurability is derived from actual separate continuities. -/
theorem line_remainder_joint_measurable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) :
    Measurable (fun P : ℝ×ℝ => lineRemainder p ell hell c hc P.2 Y P.1) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun X => actual_line_remainder_continuous p ell hell c hc X Y)
    (fun ξ => (line_remainder_spatial_continuous p ell hell c hc ξ Y).measurable)

noncomputable def weightedTest (c : ℝ) (φ : ℝ×ℝ → ℂ) (P : ℝ×ℝ) : ℂ :=
  Complex.exp ((c*P.1:ℝ):ℂ)*φ P

noncomputable def remainderTestIntegrand (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) (φ : ℝ×ℝ → ℂ) (P : ℝ×(ℝ×ℝ)) : ℂ :=
  Complex.exp (-Complex.I*(P.1:ℂ)*(P.2.1:ℂ))*
    lineRemainder p ell hell c hc P.2.2 Y P.1 * weightedTest c φ P.2

/-- Weighted compact tests remain compact and continuous; the exponential
weight is explicit rather than encoded in an assumed transform identity. -/
theorem weightedTest_continuous (c : ℝ) {φ : ℝ×ℝ → ℂ} (hφ : Continuous φ) :
    Continuous (weightedTest c φ) := by unfold weightedTest;fun_prop

theorem weightedTest_compact (c : ℝ) {φ : ℝ×ℝ → ℂ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (weightedTest c φ) := hφc.mul_left

/-- Task-specific Fubini adapter for a uniform Lorentz-bounded residual. -/
theorem modulated_product_integrable (R : ℝ → ℝ → ℂ) (ψ : ℝ×ℝ → ℂ)
    (hR : Measurable (Function.uncurry R)) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (B : ℝ) (hb : ∀ ξ X : ℝ, ‖R ξ X‖ ≤ B/(1+ξ^2)) :
    Integrable (fun P : ℝ×(ℝ×ℝ) => Complex.exp (-Complex.I*(P.1:ℂ)*(P.2.1:ℂ))*R P.1 P.2.2*ψ P.2)
      (volume.prod (volume : Measure (ℝ×ℝ))) := by
  have hψi : Integrable ψ (volume : Measure (ℝ×ℝ)) := hψ.integrable_of_hasCompactSupport hψc
  have hfreq : Integrable (fun ξ : ℝ => B/(1+ξ^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
  have hmajor : Integrable (fun P : ℝ×(ℝ×ℝ) => B/(1+P.1^2) * ‖ψ P.2‖)
      (volume.prod (volume : Measure (ℝ×ℝ))) := hfreq.mul_prod hψi.norm
  have hRad : Measurable (fun P : ℝ×(ℝ×ℝ) => R P.1 P.2.2) :=
    hR.comp (measurable_fst.prodMk measurable_snd.snd)
  have he : Measurable (fun P : ℝ×(ℝ×ℝ) => Complex.exp (-Complex.I*(P.1:ℂ)*(P.2.1:ℂ))) := by
    apply Continuous.measurable
    fun_prop
  have hm : AEStronglyMeasurable
      (fun P : ℝ×(ℝ×ℝ) => Complex.exp (-Complex.I*(P.1:ℂ)*(P.2.1:ℂ))*R P.1 P.2.2*ψ P.2)
      (volume.prod (volume : Measure (ℝ×ℝ))) :=
    ((he.mul hRad).mul (hψ.measurable.comp measurable_snd)).aestronglyMeasurable
  apply hmajor.mono' hm
  filter_upwards [] with P
  simp only [norm_mul,fourier_norm,Complex.ofReal_im,zero_mul,Real.exp_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (hb P.1 P.2.2) (norm_nonneg _)

/-- Full xi times spacetime product integrability, for the ACTUAL residual. -/
theorem actual_remainder_test_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (remainderTestIntegrand p ell hell c hc Y φ)
      (volume.prod (volume : Measure (ℝ×ℝ))) := by
  obtain ⟨B,_hB,hb⟩ := actual_remainder_uniform_majorant p ell hell c hc
  exact modulated_product_integrable (fun ξ X => lineRemainder p ell hell c hc X Y ξ)
    (weightedTest c φ) (line_remainder_joint_measurable p ell hell c hc Y)
    (weightedTest_continuous c hφ) (weightedTest_compact c hφc) B (fun ξ X => hb ξ X Y)

/-- Actual IFT residual paired with any continuous compact spacetime test.
The full product Fubini condition is proved, not supplied by the caller. -/
theorem actual_remainder_pairing (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ P : ℝ×ℝ, remainderIFT p ell hell c hc P.2 Y P.1 * φ P) =
      (1/(2*Real.pi:ℂ)) * ∫ ξ : ℝ, ∫ P : ℝ×ℝ,
        remainderTestIntegrand p ell hell c hc Y φ (ξ,P) := by
  have hi := actual_remainder_test_integrable p ell hell c hc Y hφ hφc
  calc
    _ = ∫ P : ℝ×ℝ, (1/(2*Real.pi:ℂ)) *
        (∫ ξ : ℝ, remainderTestIntegrand p ell hell c hc Y φ (ξ,P)) := by
      apply integral_congr_ae
      filter_upwards [] with P
      unfold remainderIFT remainderTestIntegrand modulatedRemainder weightedTest
      simp only [Prod.fst,Prod.snd]
      rw [integral_mul_const]
      ring
    _ = (1/(2*Real.pi:ℂ)) * ∫ P : ℝ×ℝ, ∫ ξ : ℝ,
        remainderTestIntegrand p ell hell c hc Y φ (ξ,P) := integral_const_mul _ _
    _ = _ := congrArg (fun z : ℂ => (1/(2*Real.pi:ℂ))*z)
      (integral_integral_swap (f := fun ξ P => remainderTestIntegrand p ell hell c hc Y φ (ξ,P)) hi).symm

/-- The time residual pairing is itself absolutely integrable on spacetime. -/
theorem actual_remainder_pairing_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => remainderIFT p ell hell c hc P.2 Y P.1 * φ P) := by
  have hi := actual_remainder_test_integrable p ell hell c hc Y hφ hφc
  have hinner : Integrable (fun P : ℝ×ℝ => ∫ ξ : ℝ,
      remainderTestIntegrand p ell hell c hc Y φ (ξ,P)) := hi.integral_prod_right
  apply (hinner.const_mul (1/(2*Real.pi:ℂ))).congr
  exact Eventually.of_forall (fun P => by
    unfold remainderIFT remainderTestIntegrand modulatedRemainder weightedTest
    simp only [Prod.fst,Prod.snd]
    rw [integral_mul_const]
    ring)


/-- At fixed frequency the spacetime pairing reduces to its temporal transform. -/
theorem remainder_inner_laplace (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y ξ : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ P : ℝ×ℝ, remainderTestIntegrand p ell hell c hc Y φ (ξ,P)) =
      ∫ X : ℝ, lineRemainder p ell hell c hc X Y ξ * laplaceTest φ (lineS c ξ) X := by
  have hR : Continuous (fun P : ℝ×ℝ => lineRemainder p ell hell c hc P.2 Y ξ) :=
    (line_remainder_spatial_continuous p ell hell c hc ξ Y).comp continuous_snd
  have hphase : Continuous (fun P : ℝ×ℝ => Complex.exp (-Complex.I*(ξ:ℂ)*(P.1:ℂ))) := by fun_prop
  have hcont : Continuous (fun P : ℝ×ℝ => remainderTestIntegrand p ell hell c hc Y φ (ξ,P)) :=
    (hphase.mul hR).mul (weightedTest_continuous c hφ)
  have hcompact : HasCompactSupport (fun P : ℝ×ℝ => remainderTestIntegrand p ell hell c hc Y φ (ξ,P)) :=
    (weightedTest_compact c hφc).mul_left
  have hi : Integrable (fun P : ℝ×ℝ => remainderTestIntegrand p ell hell c hc Y φ (ξ,P))
      (volume.prod volume) := hcont.integrable_of_hasCompactSupport hcompact
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [] with X
  calc
    _ = ∫ T : ℝ, lineRemainder p ell hell c hc X Y ξ *
        (Complex.exp (lineS c ξ*(T:ℂ))*φ (T,X)) := by
      apply integral_congr_ae
      filter_upwards [] with T
      have he : Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*Complex.exp (((c*T:ℝ):ℂ)) =
          Complex.exp (lineS c ξ*(T:ℂ)) := by
        rw [←Complex.exp_add]
        congr 1
        unfold lineS
        push_cast
        ring
      dsimp only [remainderTestIntegrand,weightedTest,Prod.fst,Prod.snd]
      calc
        _ = (Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*Complex.exp (((c*T:ℝ):ℂ)))*
            (lineRemainder p ell hell c hc X Y ξ*φ (T,X)) := by ring
        _ = _ := by rw [he];ring
    _ = _ := integral_const_mul _ _

/-- The actual IFT residual pairing is the ordinary frequency/spatial pairing. -/
theorem actual_remainder_pairing_laplace (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ P : ℝ×ℝ, remainderIFT p ell hell c hc P.2 Y P.1 * φ P) =
      (1/(2*Real.pi:ℂ)) * ∫ ξ : ℝ, ∫ X : ℝ,
        lineRemainder p ell hell c hc X Y ξ * laplaceTest φ (lineS c ξ) X := by
  rw [actual_remainder_pairing p ell hell c hc Y hφ hφc]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun ξ => remainder_inner_laplace p ell hell c hc Y ξ hφ hφc)


end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.actual_remainder_test_integrable
#print axioms RWZ.RetardedInverseWeak.actual_remainder_pairing
