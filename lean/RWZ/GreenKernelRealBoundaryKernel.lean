import RWZ.GreenKernelRealBoundaryBasis
import RWZ.GreenKernelIntegral

/-! The existing actual radial quotient on the new real boundary and,
for physical RW/Z, the entire closed nonzero half-plane. No kernel or
physical family is redefined. All source conclusions consume a W whose
nonvanishing is PROVED here or in the frozen positive-energy theorem.
-/
namespace RWZ.GreenKernel.RealBoundary
open Set Filter MeasureTheory
open scoped Topology

theorem denominator_actual_value {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    denominator (Volt.inClassical hs hs0 hV hVc) (Volt.upClassical hs hs0 hV hVc) =
      RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
        (complexHorizonIN (reflectedPotential V) s (-0))
        (deriv (fun X => complexHorizonIN (reflectedPotential V) s (-X)) 0) := rfl

theorem radial_kernel_actual_value {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X Y : ℝ) :
    radialKernel (Volt.inClassical hs hs0 hV hVc) (Volt.upClassical hs hs0 hV hVc) X Y =
      complexHorizonIN V s (min X Y)*
        complexHorizonIN (reflectedPotential V) s (-(max X Y))/
      RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
        (complexHorizonIN (reflectedPotential V) s (-0))
        (deriv (fun Z => complexHorizonIN (reflectedPotential V) s (-Z)) 0) := rfl

theorem actual_real_kernel_continuous {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Continuous (fun P : ℝ × ℝ => radialKernel (Volt.inClassical hs.ge hs0 hV hVc)
      (Volt.upClassical hs.ge hs0 hV hVc) P.1 P.2) := radialKernel_continuous _ _

theorem actual_real_kernel_reciprocity {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X Y : ℝ) :
    radialKernel (Volt.inClassical hs.ge hs0 hV hVc) (Volt.upClassical hs.ge hs0 hV hVc) X Y =
      radialKernel (Volt.inClassical hs.ge hs0 hV hVc) (Volt.upClassical hs.ge hs0 hV hVc) Y X :=
  radialKernel_reciprocity _ _ X Y

theorem actual_real_kernel_jump {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (Y : ℝ) :
    derivWithin (fun X => radialKernel (Volt.inClassical hs.ge hs0 hV hVc)
        (Volt.upClassical hs.ge hs0 hV hVc) X Y) (Ici Y) Y -
      derivWithin (fun X => radialKernel (Volt.inClassical hs.ge hs0 hV hVc)
        (Volt.upClassical hs.ge hs0 hV hVc) X Y) (Iic Y) Y = 1 :=
  radialKernel_derivative_jump _ _ (constructed_W_nonzero hs hs0 hV hVc) Y

theorem actual_real_kernel_ode {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V)
    {X Y : ℝ} (hXY : X ≠ Y) :
    deriv (deriv (fun Z => radialKernel (Volt.inClassical hs.ge hs0 hV hVc)
        (Volt.upClassical hs.ge hs0 hV hVc) Z Y)) X =
      (s^2+(V X:ℂ))*radialKernel (Volt.inClassical hs.ge hs0 hV hVc)
        (Volt.upClassical hs.ge hs0 hV hVc) X Y := radialKernel_ode _ _ hXY

/-- Actual finite-cutoff source equation with the +1 source convention.
This is not a whole-line inverse or frequency inversion claim. -/
theorem actual_real_finite_source {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V)
    {f : ℝ → ℂ} (hf : Continuous f) {a b X : ℝ} (ha : a < X) (hb : X < b) :
    deriv (deriv (finiteKernelIntegral (Volt.inClassical hs.ge hs0 hV hVc)
        (Volt.upClassical hs.ge hs0 hV hVc) f a b)) X =
      (s^2+(V X:ℂ))*finiteKernelIntegral (Volt.inClassical hs.ge hs0 hV hVc)
        (Volt.upClassical hs.ge hs0 hV hVc) f a b X+f X :=
  finiteKernelIntegral_ode _ _ (constructed_W_nonzero hs hs0 hV hVc) hf ha hb

/-- Explicit s=-ik dictionary at real k!=0: the source has the paper's
+ sign for d_X^2+k^2-V. This remains a finite spatial integral theorem. -/
theorem actual_real_frequency_source {V : ℝ → ℝ} (k : ℝ) (hk : k ≠ 0)
    (hV : Integrable V) (hVc : Continuous V) {f : ℝ → ℂ} (hf : Continuous f)
    {a b X : ℝ} (ha : a < X) (hb : X < b) :
    deriv (deriv (finiteKernelIntegral
        (Volt.inClassical (s:=-Complex.I*(k:ℂ)) (by simp)
          (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)) hV hVc)
        (Volt.upClassical (s:=-Complex.I*(k:ℂ)) (by simp)
          (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)) hV hVc)
        f a b)) X + ((k:ℂ)^2-(V X:ℂ))*finiteKernelIntegral
        (Volt.inClassical (s:=-Complex.I*(k:ℂ)) (by simp)
          (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)) hV hVc)
        (Volt.upClassical (s:=-Complex.I*(k:ℂ)) (by simp)
          (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)) hV hVc)
        f a b X = f X := by
  rw [actual_real_finite_source (by simp) _ hV hVc hf ha hb]
  have hi : (-Complex.I*(k:ℂ))^2 = -(k:ℂ)^2 := by
    rw [mul_pow,neg_sq,Complex.I_sq]
    ring
  conv_lhs => lhs; lhs; lhs; lhs; rw [hi]
  ring

/-- Physical positive RW/Z combines boundary current and interior energy.
The caller supplies neither W!=0 nor a mass inequality. -/
theorem physical_closed_W_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    denominator
      (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1)
      (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1) ≠ 0 := by
  by_cases hz : s.re = 0
  · exact physical_real_W_nonzero p ell hell hz hs0
  · exact Volt.physical_all_UHP_W_nonzero p ell hell (lt_of_le_of_ne hs (Ne.symm hz))

theorem physical_closed_kernel_jump (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (Y : ℝ) :
    derivWithin (fun X => radialKernel
        (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1)
        (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1) X Y) (Ici Y) Y -
      derivWithin (fun X => radialKernel
        (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1)
        (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1) X Y) (Iic Y) Y = 1 :=
  radialKernel_derivative_jump _ _ (physical_closed_W_nonzero p ell hell hs hs0) Y

theorem physical_closed_finite_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) {f : ℝ → ℂ} (hf : Continuous f)
    {a b X : ℝ} (ha : a < X) (hb : X < b) :
    deriv (deriv (finiteKernelIntegral
        (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1)
        (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1) f a b)) X =
      (s^2+(physicalPotential p ell X:ℂ))*finiteKernelIntegral
        (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1)
        (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1) f a b X+f X :=
  finiteKernelIntegral_ode _ _ (physical_closed_W_nonzero p ell hell hs hs0) hf ha hb

end RWZ.GreenKernel.RealBoundary

#print axioms RWZ.GreenKernel.RealBoundary.actual_real_kernel_jump
#print axioms RWZ.GreenKernel.RealBoundary.actual_real_finite_source
#print axioms RWZ.GreenKernel.RealBoundary.actual_real_frequency_source
#print axioms RWZ.GreenKernel.RealBoundary.physical_closed_W_nonzero
#print axioms RWZ.GreenKernel.RealBoundary.physical_closed_finite_source
