import RWZ.GreenKernelVolterraHolomorphic
import RWZ.PhysicalUpperKernel

/-! Reflected UP, the actual Wronskian, and the full physical quotient.
Only existing solution values are used. The raw min/max formula provides
a total expression for holomorphy; its equality to MAIN's existing
upperPhysicalKernel is proved on the actual open domain.
-/
namespace RWZ.GreenKernel.Volt.Hol
open Set Filter MeasureTheory
open scoped Topology

theorem up_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    DifferentiableOn ℂ (fun s => complexHorizonIN (reflectedPotential V) s (-X))
      complexHorizonHalfPlane :=
  in_holomorphic (reflectedPotential_integrable hV) (hVc.comp continuous_neg) (-X)

theorem up_derivative_value {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 < s.re) (X : ℝ) :
    deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X =
      -deriv (complexHorizonIN (reflectedPotential V) s) (-X) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  let H := inClassical hs.le hs0 (reflectedPotential_integrable hV) (hVc.comp continuous_neg)
  change deriv (H.value ∘ Neg.neg) X = -deriv H.value (-X)
  simpa only [neg_smul,one_smul] using
    ((H.hasDeriv_value (-X)).scomp X (hasDerivAt_id X).neg).deriv

theorem up_derivative_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) :
    DifferentiableOn ℂ
      (fun s => deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X)
      complexHorizonHalfPlane := by
  intro s hs
  have hh := (derivative_holomorphic (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg) (-X)).neg.differentiableAt
      (complex_horizon_halfplane_open.mem_nhds hs)
  have he : (fun v => deriv (fun Y => complexHorizonIN (reflectedPotential V) v (-Y)) X)
      =ᶠ[𝓝 s] (fun v => -deriv (complexHorizonIN (reflectedPotential V) v) (-X)) := by
    filter_upwards [complex_horizon_halfplane_open.mem_nhds hs] with v hv
    exact up_derivative_value hV hVc hv X
  exact (hh.hasDerivAt.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt

theorem wronskian_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    DifferentiableOn ℂ
      (fun s => RWZ.wronskian
        (complexHorizonIN V s X) (deriv (complexHorizonIN V s) X)
        (complexHorizonIN (reflectedPotential V) s (-X))
        (deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X))
      complexHorizonHalfPlane :=
  ((in_holomorphic hV hVc X).mul (up_derivative_holomorphic hV hVc X)).sub
    ((up_holomorphic hV hVc X).mul (derivative_holomorphic hV hVc X))

theorem up_full_state_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    AnalyticOnNhd ℂ
      (fun s => (complexHorizonIN (reflectedPotential V) s (-X),
        deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X))
      complexHorizonHalfPlane :=
  ((up_holomorphic hV hVc X).prodMk (up_derivative_holomorphic hV hVc X)).analyticOnNhd
    complex_horizon_halfplane_open

theorem wronskian_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    AnalyticOnNhd ℂ
      (fun s => RWZ.wronskian
        (complexHorizonIN V s X) (deriv (complexHorizonIN V s) X)
        (complexHorizonIN (reflectedPotential V) s (-X))
        (deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X))
      complexHorizonHalfPlane :=
  (wronskian_holomorphic hV hVc X).analyticOnNhd complex_horizon_halfplane_open

/-- Exact source-Wronskian dictionary, including the reflected derivative
sign. This is the denominator of the actual classical solution pair. -/
theorem denominator_value {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 < s.re) :
    denominator (inClassical hs.le (by intro he; simp [he] at hs) hV hVc)
      (upClassical hs.le (by intro he; simp [he] at hs) hV hVc) =
      RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
        (complexHorizonIN (reflectedPotential V) s (-0))
        (deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) 0) := rfl

theorem quotient_value {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 < s.re) (X Y : ℝ) :
    radialKernel (inClassical hs.le (by intro he; simp [he] at hs) hV hVc)
      (upClassical hs.le (by intro he; simp [he] at hs) hV hVc) X Y =
      complexHorizonIN V s (min X Y)*
        complexHorizonIN (reflectedPotential V) s (-(max X Y)) /
      RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
        (complexHorizonIN (reflectedPotential V) s (-0))
        (deriv (fun Z => complexHorizonIN (reflectedPotential V) s (-Z)) 0) := rfl

theorem wronskian_nonzero {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (hpos : ∀ X, 0 ≤ V X) {s : ℂ} (hs : 0 < s.re) :
    RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
      (complexHorizonIN (reflectedPotential V) s (-0))
      (deriv (fun Z => complexHorizonIN (reflectedPotential V) s (-Z)) 0) ≠ 0 := by
  rw [←denominator_value hV hVc hs]
  exact positive_constructed_W_nonzero hs hV hVc hpos

/-- Actual full Green quotient, with derived nonzero W and no desired
parameter-analyticity or kernel bound as a premise. -/
theorem quotient_holomorphic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (hpos : ∀ X, 0 ≤ V X) (X Y : ℝ) :
    DifferentiableOn ℂ
      (fun s => complexHorizonIN V s (min X Y)*
        complexHorizonIN (reflectedPotential V) s (-(max X Y)) /
        RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
          (complexHorizonIN (reflectedPotential V) s (-0))
          (deriv (fun Z => complexHorizonIN (reflectedPotential V) s (-Z)) 0))
      complexHorizonHalfPlane :=
  ((in_holomorphic hV hVc (min X Y)).mul (up_holomorphic hV hVc (max X Y))).div
    (wronskian_holomorphic hV hVc 0) (fun _ hs => wronskian_nonzero hV hVc hpos hs)

theorem quotient_analytic {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (hpos : ∀ X, 0 ≤ V X) (X Y : ℝ) :
    AnalyticOnNhd ℂ
      (fun s => complexHorizonIN V s (min X Y)*
        complexHorizonIN (reflectedPotential V) s (-(max X Y)) /
        RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
          (complexHorizonIN (reflectedPotential V) s (-0))
          (deriv (fun Z => complexHorizonIN (reflectedPotential V) s (-Z)) 0))
      complexHorizonHalfPlane :=
  (quotient_holomorphic hV hVc hpos X Y).analyticOnNhd complex_horizon_halfplane_open

theorem physical_quotient_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X Y : ℝ) :
    AnalyticOnNhd ℂ
      (fun s => complexHorizonIN (physicalPotential p ell) s (min X Y)*
        complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-(max X Y)) /
        RWZ.wronskian (complexHorizonIN (physicalPotential p ell) s 0)
          (deriv (complexHorizonIN (physicalPotential p ell) s) 0)
          (complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-0))
          (deriv (fun Z => complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-Z)) 0))
      complexHorizonHalfPlane :=
  quotient_analytic (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
    (fun X => ((physical_potential_properties p ell hell).2.2 X).le) X Y

/-- Read-only consumption of MAIN's existing physical kernel. No second
physical family or canonical/parity implementation is introduced here. -/
theorem upperPhysicalKernel_value (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (X Y : ℝ) :
    upperPhysicalKernel p ell hell s hs X Y =
      complexHorizonIN (physicalPotential p ell) s (min X Y)*
        complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-(max X Y)) /
        RWZ.wronskian (complexHorizonIN (physicalPotential p ell) s 0)
          (deriv (complexHorizonIN (physicalPotential p ell) s) 0)
          (complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-0))
          (deriv (fun Z => complexHorizonIN (reflectedPotential (physicalPotential p ell)) s (-Z)) 0) := rfl

end RWZ.GreenKernel.Volt.Hol

#print axioms RWZ.GreenKernel.Volt.Hol.wronskian_holomorphic
#print axioms RWZ.GreenKernel.Volt.Hol.quotient_analytic
#print axioms RWZ.GreenKernel.Volt.Hol.physical_quotient_analytic
#print axioms RWZ.GreenKernel.Volt.Hol.upperPhysicalKernel_value
