import RWZ.GreenKernelRealBoundaryWronskian

/-! Opposite-frequency basis with explicit state order. With the existing
W(f,g)=f*g'-g*f', the right ordered pair is (UP(-s),UP(s)), giving -2s.
The reversed pair (UP(s),UP(-s)) has +2s. No frequency-bank continuation
or conjugacy of the entire constructed families is assumed.
-/
namespace RWZ.GreenKernel.RealBoundary
open Set Filter MeasureTheory
open scoped Topology

theorem wronskian_functions_constant {A : ℝ → ℂ} {f g : ℝ → ℂ}
    (hfd : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) (A X*f X) X)
    (hgd : ∀ X, HasDerivAt g (deriv g X) X)
    (hgdd : ∀ X, HasDerivAt (deriv g) (A X*g X) X) (X Y : ℝ) :
    RWZ.wronskian (f X) (deriv f X) (g X) (deriv g X) =
      RWZ.wronskian (f Y) (deriv f Y) (g Y) (deriv g Y) := by
  have hd (Z : ℝ) : HasDerivAt
      (fun t => RWZ.wronskian (f t) (deriv f t) (g t) (deriv g t)) 0 Z := by
    convert ((hfd Z).mul (hgdd Z)).sub ((hgd Z).mul (hfdd Z)) using 1
    dsimp [RWZ.wronskian]
    ring
  exact is_const_of_deriv_eq_zero (fun Z => (hd Z).differentiableAt)
    (fun Z => (hd Z).deriv) X Y

theorem opposite_phase_mul (s : ℂ) (X : ℝ) :
    Complex.exp (s*(X:ℂ))*Complex.exp ((-s)*(X:ℂ)) = 1 := by
  rw [←Complex.exp_add]
  convert Complex.exp_zero using 1
  congr 1
  ring

theorem left_basis_formula {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    RWZ.wronskian (complexHorizonIN V s X) (deriv (complexHorizonIN V s) X)
      (complexHorizonIN V (-s) X) (deriv (complexHorizonIN V (-s)) X) =
    complexHorizonEnvelope V s X*((-s)*complexHorizonEnvelope V (-s) X+
      complexHorizonFlux V (-s) X)-
    complexHorizonEnvelope V (-s) X*(s*complexHorizonEnvelope V s X+
      complexHorizonFlux V s X) := by
  rw [(Volt.in_derivative hs.ge hs0 hV hVc X).deriv,
    (Volt.in_derivative (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc X).deriv]
  unfold RWZ.wronskian complexHorizonIN complexHorizonINprime
  calc
    _ = (Complex.exp (s*(X:ℂ))*Complex.exp ((-s)*(X:ℂ)))*
        (complexHorizonEnvelope V s X*((-s)*complexHorizonEnvelope V (-s) X+
          complexHorizonFlux V (-s) X)-
        complexHorizonEnvelope V (-s) X*(s*complexHorizonEnvelope V s X+
          complexHorizonFlux V s X)) := by ring
    _ = _ := by rw [opposite_phase_mul,one_mul]

/-- Both actual unit state rows, with reciprocal phases, determine W.
No oscillatory phase is assigned a limit. -/
theorem left_basis_limit {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (fun X => RWZ.wronskian
      (complexHorizonIN V s X) (deriv (complexHorizonIN V s) X)
      (complexHorizonIN V (-s) X) (deriv (complexHorizonIN V (-s)) X))
      atBot (𝓝 (-2*s)) := by
  have hF := Volt.envelope_atBot hs.ge hs0 hV hVc
  have hG := Volt.flux_atBot hs.ge hs0 hV hVc
  have hFm := Volt.envelope_atBot (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc
  have hGm := Volt.flux_atBot (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc
  have ht := (hF.mul ((hFm.const_mul (-s)).add hGm)).sub
    (hFm.mul ((hF.const_mul s).add hG))
  have he : (1:ℂ)*((-s)*1+0)-1*(s*1+0) = -2*s := by ring
  rw [he] at ht
  exact ht.congr' (Eventually.of_forall (fun X => (left_basis_formula hs hs0 hV hVc X).symm))

theorem left_basis_wronskian {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    RWZ.wronskian (complexHorizonIN V s X) (deriv (complexHorizonIN V s) X)
      (complexHorizonIN V (-s) X) (deriv (complexHorizonIN V (-s)) X) = -2*s := by
  let H := Volt.inClassical hs.ge hs0 hV hVc
  let G := Volt.inClassical (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc
  have hgdd (Y : ℝ) : HasDerivAt (deriv G.value) ((s^2+(V Y:ℂ))*G.value Y) Y := by
    simpa only [neg_sq] using G.hasDeriv_first Y
  have hc (Y : ℝ) := wronskian_functions_constant H.hasDeriv_value H.hasDeriv_first
    G.hasDeriv_value hgdd Y X
  have ht : Tendsto (fun Y => RWZ.wronskian
      (complexHorizonIN V s Y) (deriv (complexHorizonIN V s) Y)
      (complexHorizonIN V (-s) Y) (deriv (complexHorizonIN V (-s)) Y)) atBot
      (𝓝 (RWZ.wronskian (complexHorizonIN V s X) (deriv (complexHorizonIN V s) X)
        (complexHorizonIN V (-s) X) (deriv (complexHorizonIN V (-s)) X))) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hc Y).symm))
  exact tendsto_nhds_unique ht (left_basis_limit hs hs0 hV hVc)

/-- Right-end state order is (UP(-s),UP(s)); W=-2s for THIS order. -/
theorem right_basis_wronskian {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    RWZ.wronskian
      ((Volt.upClassical (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc).value X)
      (deriv (Volt.upClassical (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc).value X)
      ((Volt.upClassical hs.ge hs0 hV hVc).value X)
      (deriv (Volt.upClassical hs.ge hs0 hV hVc).value X) = -2*s := by
  rw [up_derivative,up_derivative]
  have hw := left_basis_wronskian (by simp [hs]) (neg_ne_zero.mpr hs0)
    (reflectedPotential_integrable hV) (hVc.comp continuous_neg) (-X)
  change RWZ.wronskian (complexHorizonIN (reflectedPotential V) (-s) (-X))
    (-deriv (complexHorizonIN (reflectedPotential V) (-s)) (-X))
    (complexHorizonIN (reflectedPotential V) s (-X))
    (-deriv (complexHorizonIN (reflectedPotential V) s) (-X)) = _
  simp only [neg_neg] at hw
  dsimp [RWZ.wronskian] at hw ⊢
  linear_combination -hw

/-- Reversing the stated right-end basis reverses its Wronskian sign. -/
theorem right_basis_wronskian_reversed {V : ℝ → ℝ} {s : ℂ}
    (hs : s.re = 0) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    RWZ.wronskian ((Volt.upClassical hs.ge hs0 hV hVc).value X)
      (deriv (Volt.upClassical hs.ge hs0 hV hVc).value X)
      ((Volt.upClassical (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc).value X)
      (deriv (Volt.upClassical (by simp [hs]) (neg_ne_zero.mpr hs0) hV hVc).value X) = 2*s := by
  have hw := right_basis_wronskian hs hs0 hV hVc X
  dsimp [RWZ.wronskian] at hw ⊢
  linear_combination -hw

end RWZ.GreenKernel.RealBoundary

#print axioms RWZ.GreenKernel.RealBoundary.left_basis_wronskian
#print axioms RWZ.GreenKernel.RealBoundary.right_basis_wronskian
#print axioms RWZ.GreenKernel.RealBoundary.right_basis_wronskian_reversed
