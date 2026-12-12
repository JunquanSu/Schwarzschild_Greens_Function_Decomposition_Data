import RWZ.GreenKernelRealBoundary

namespace RWZ.GreenKernel.RealBoundary
open Set Filter MeasureTheory
open scoped Topology

theorem imaginary_nonzero {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) : s.im ≠ 0 := by
  intro hi
  apply hs0
  exact Complex.ext hs hi

theorem current_scale (c : ℂ) (f fp : ℝ → ℂ) (X : ℝ) :
    current (fun t => c*f t) (fun t => c*fp t) X =
      Complex.normSq c*current f fp X := by
  unfold current
  have he : starRingEnd ℂ (c*f X)*(c*fp X) =
      (Complex.normSq c:ℂ)*(starRingEnd ℂ (f X)*fp X) := by
    rw [Complex.normSq_eq_conj_mul_self,map_mul]
    ring
  rw [he]
  simp

/-- Zero W determines one common initial state. Global scalar ODE
uniqueness propagates this to a single constant multiple on the whole line.
Only U being nontrivial, not either solution being globally zero-free,
is needed in this auxiliary lemma. -/
theorem zero_denominator_dependence {A : ℝ → ℂ} (hA : Continuous A)
    (H U : ClassicalSolution A) (hU : ∃ X, U.value X ≠ 0)
    (hW : denominator H U = 0) :
    ∃ c : ℂ, H.value = fun X => c*U.value X := by
  obtain ⟨X0,hU0⟩ := hU
  let c := H.value X0/U.value X0
  let g : ℝ → ℂ := fun X => c*U.value X
  have hgd' (X : ℝ) : HasDerivAt g (c*deriv U.value X) X :=
    (U.hasDeriv_value X).const_mul c
  have hgd (X : ℝ) : HasDerivAt g (deriv g X) X := by
    rw [(hgd' X).deriv]
    exact hgd' X
  have hgdd (X : ℝ) : HasDerivAt (deriv g) (A X*g X) X := by
    rw [show deriv g = fun t => c*deriv U.value t from funext (fun t => (hgd' t).deriv)]
    convert (U.hasDeriv_first X).const_mul c using 1
    dsimp [g]
    ring
  have h0 : H.value X0 = g X0 := by dsimp [g,c]; field_simp
  have h1 : deriv H.value X0 = deriv g X0 := by
    rw [(hgd' X0).deriv]
    have hw := wronskianAt_eq_denominator H U X0
    rw [hW] at hw
    dsimp [wronskianAt,RWZ.wronskian] at hw
    dsimp [c]
    field_simp
    linear_combination -hw
  exact ⟨c,complex_scalar_ode_initial_unique hA H.hasDeriv_value H.hasDeriv_first
    hgd hgdd X0 h0 h1⟩

/-- ACTUAL nonzero-frequency real boundary: neither V>=0 nor a mass
cutoff is assumed. Both current values below are derived from the SAME
unit Volterra states, not supplied by the caller. -/
theorem constructed_W_nonzero {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    denominator (Volt.inClassical hs.ge hs0 hV hVc)
      (Volt.upClassical hs.ge hs0 hV hVc) ≠ 0 := by
  intro hW
  let H := Volt.inClassical hs.ge hs0 hV hVc
  let U := Volt.upClassical hs.ge hs0 hV hVc
  obtain ⟨c,he⟩ := zero_denominator_dependence (by fun_prop) H U
    (Volt.upClassical_nontrivial hs.ge hs0 hV hVc) hW
  have hp : deriv H.value = fun X => c*deriv U.value X := by
    rw [he]
    exact funext (fun X => ((U.hasDeriv_value X).const_mul c).deriv)
  have hcur : s.im = Complex.normSq c*(-s.im) := by
    calc
      s.im = current H.value (deriv H.value) 0 := (in_current hs hs0 hV hVc 0).symm
      _ = current (fun X => c*U.value X) (fun X => c*deriv U.value X) 0 := by rw [hp,he]
      _ = Complex.normSq c*current U.value (deriv U.value) 0 := current_scale c _ _ 0
      _ = _ := by rw [up_current hs hs0 hV hVc 0]
  have hz : (1+Complex.normSq c)*s.im = 0 := by nlinarith [hcur]
  exact (mul_ne_zero (ne_of_gt (by have := Complex.normSq_nonneg c; positivity))
    (imaginary_nonzero hs hs0)) hz

/-- The current also proves that each actual boundary column has no real
spatial zero. This is a conclusion specific to Im(s)!=0. -/
theorem actual_IN_ne_zero {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    complexHorizonIN V s X ≠ 0 := by
  intro hz
  have hc := in_current hs hs0 hV hVc X
  simp [current,hz] at hc
  exact imaginary_nonzero hs hs0 hc.symm

theorem actual_UP_ne_zero {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    (Volt.upClassical hs.ge hs0 hV hVc).value X ≠ 0 :=
  actual_IN_ne_zero hs hs0 (reflectedPotential_integrable hV) (hVc.comp continuous_neg) (-X)

theorem physical_real_W_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) :
    denominator
      (Volt.inClassical hs.ge hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1)
      (Volt.upClassical hs.ge hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1) ≠ 0 :=
  constructed_W_nonzero hs hs0 _ _

theorem actual_wronskian_nonzero_at {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    wronskianAt (Volt.inClassical hs.ge hs0 hV hVc)
      (Volt.upClassical hs.ge hs0 hV hVc) X ≠ 0 := by
  rw [wronskianAt_eq_denominator]
  exact constructed_W_nonzero hs hs0 hV hVc

end RWZ.GreenKernel.RealBoundary

#print axioms RWZ.GreenKernel.RealBoundary.zero_denominator_dependence
#print axioms RWZ.GreenKernel.RealBoundary.constructed_W_nonzero
#print axioms RWZ.GreenKernel.RealBoundary.physical_real_W_nonzero
