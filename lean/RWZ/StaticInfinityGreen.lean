import RWZ.StaticInfinity

namespace RWZ
open Set Filter MeasureTheory GreenKernel
open scoped Topology
set_option maxHeartbeats 2000000

theorem static_infinity_cast_state {P V : ℝ → ℝ} (hd : ∀ x, DifferentiableAt ℝ P x)
    (hdd : ∀ x, HasDerivAt (deriv P) (V x*P x) x) :
    (∀ x, HasDerivAt (fun y => (P y:ℂ)) (deriv (fun y => (P y:ℂ)) x) x) ∧
      (∀ x, HasDerivAt (deriv (fun y => (P y:ℂ))) ((V x:ℂ)*(P x:ℂ)) x) := by
  have hdcast (x : ℝ) := (hd x).hasDerivAt.ofReal_comp
  have he : deriv (fun y => (P y:ℂ)) = fun y => ((deriv P y:ℝ):ℂ) := funext (fun x => (hdcast x).deriv)
  constructor
  · intro x
    exact (hdcast x).differentiableAt.hasDerivAt
  · intro x
    rw [he]
    simpa only [Complex.ofReal_mul] using (hdd x).ofReal_comp

noncomputable def staticInfinityLeft (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ClassicalSolution (fun x => (physicalPotential p ell x:ℂ)) :=
  classicalOfState (Complex.continuous_ofReal.comp (physical_potential_properties p ell hell).1)
    (fun x => (staticInfinityHorizon p ell x:ℂ))
    (static_infinity_cast_state (static_infinity_horizon_state p ell hell).1
      (static_infinity_horizon_state p ell hell).2).1
    (static_infinity_cast_state (static_infinity_horizon_state p ell hell).1
      (static_infinity_horizon_state p ell hell).2).2

noncomputable def staticInfinityRight (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ClassicalSolution (fun x => (physicalPotential p ell x:ℂ)) :=
  classicalOfState (Complex.continuous_ofReal.comp (physical_potential_properties p ell hell).1)
    (fun x => (staticInfinityMode p ell x:ℂ))
    (static_infinity_cast_state (fun x => (static_infinity_actual_mode_derivative p ell hell x).differentiableAt)
      (static_infinity_actual_mode_ode p ell hell)).1
    (static_infinity_cast_state (fun x => (static_infinity_actual_mode_derivative p ell hell x).differentiableAt)
      (static_infinity_actual_mode_ode p ell hell)).2

theorem static_infinity_green_denominator (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    denominator (staticInfinityLeft p ell hell) (staticInfinityRight p ell hell) =
      -(staticInfinityNormalization ell:ℂ) := by
  have he (P : ℝ → ℝ) (hd : DifferentiableAt ℝ P 0) :
      deriv (fun x => (P x:ℂ)) 0 = ((deriv P (0:ℝ):ℝ):ℂ) := hd.hasDerivAt.ofReal_comp.deriv
  change wronskian (staticInfinityHorizon p ell 0:ℂ)
    (deriv (fun x => (staticInfinityHorizon p ell x:ℂ)) 0) (staticInfinityMode p ell 0:ℂ)
    (deriv (fun x => (staticInfinityMode p ell x:ℂ)) 0) = _
  rw [he _ ((static_infinity_horizon_state p ell hell).1 0),
    he _ (static_infinity_actual_mode_derivative p ell hell 0).differentiableAt]
  simpa only [wronskian,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg] using
    congrArg (fun x : ℝ => (x:ℂ)) (static_infinity_actual_wronskian p ell hell 0)

theorem static_infinity_green_denominator_ne_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    denominator (staticInfinityLeft p ell hell) (staticInfinityRight p ell hell) ≠ 0 := by
  rw [static_infinity_green_denominator]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')

/-- Constructed full static Green, with a proved nonzero denominator. This
definition makes no assertion about a frequency-UP small-s limit. -/
noncomputable def staticInfinityGreen (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) : ℝ → ℝ → ℂ :=
  radialKernel (staticInfinityLeft p ell hell) (staticInfinityRight p ell hell)

theorem static_infinity_green_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    staticInfinityGreen p ell hell x y =
      (staticInfinityHorizon p ell (min x y):ℂ)*(staticInfinityMode p ell (max x y):ℂ)/
        (-(staticInfinityNormalization ell:ℂ)) := by
  unfold staticInfinityGreen radialKernel
  rw [static_infinity_green_denominator]
  rfl

theorem static_infinity_green_canonical_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    staticInfinityGreen p ell hell x y =
      canonicalHorizon (staticInfinityExpansion p ell hell) 0 (min x y)*
        (staticInfinityMode p ell (max x y):ℂ)/(-(staticInfinityNormalization ell:ℂ)) := by
  rw [static_infinity_actual_horizon,static_infinity_green_formula]

theorem static_infinity_green_reciprocity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    staticInfinityGreen p ell hell x y = staticInfinityGreen p ell hell y x :=
  radialKernel_reciprocity _ _ x y

theorem static_infinity_green_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Continuous (fun z : ℝ×ℝ => staticInfinityGreen p ell hell z.1 z.2) :=
  radialKernel_continuous _ _

theorem static_infinity_green_right_boundary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (y : ℝ) :
    Tendsto (fun x => staticInfinityGreen p ell hell x y) atTop (𝓝 0) := by
  have hu := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (static_infinity_actual_mode_decay p ell hell)
  have h := (hu.const_mul (staticInfinityHorizon p ell y:ℂ)).div_const
    (-(staticInfinityNormalization ell:ℂ))
  simp only [Complex.ofReal_zero,mul_zero,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop y] with x hx
  rw [static_infinity_green_formula,min_eq_right hx,max_eq_left hx]
  rfl

theorem static_infinity_green_left_boundary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (y : ℝ) :
    Tendsto (fun x => staticInfinityGreen p ell hell x y) atBot
      (𝓝 ((staticInfinityMode p ell y:ℂ)/(-(staticInfinityNormalization ell:ℂ)))) := by
  have hh := (static_horizon_canonical_zero_unit_state (staticInfinityExpansion p ell hell)).1
  have h := (hh.mul_const (staticInfinityMode p ell y:ℂ)).div_const
    (-(staticInfinityNormalization ell:ℂ))
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_le_atBot y] with x hx
  rw [static_infinity_green_formula,min_eq_left hx,max_eq_right hx,static_infinity_actual_horizon]

theorem static_infinity_green_source_jump (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (y : ℝ) :
    derivWithin (fun x => staticInfinityGreen p ell hell x y) (Ici y) y-
      derivWithin (fun x => staticInfinityGreen p ell hell x y) (Iic y) y = 1 :=
  radialKernel_derivative_jump _ _ (static_infinity_green_denominator_ne_zero p ell hell) y

theorem static_infinity_green_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) {x y : ℝ} (hxy : x ≠ y) :
    deriv (deriv (fun z => staticInfinityGreen p ell hell z y)) x =
      (physicalPotential p ell x:ℂ)*staticInfinityGreen p ell hell x y :=
  radialKernel_ode _ _ hxy

theorem static_infinity_green_source_action (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {f : ℝ → ℂ} (hf : Continuous f) (a b x : ℝ) :
    deriv (deriv (finiteAction (staticInfinityLeft p ell hell) (staticInfinityRight p ell hell) f a b)) x =
      (physicalPotential p ell x:ℂ)*finiteAction (staticInfinityLeft p ell hell) (staticInfinityRight p ell hell) f a b x+f x :=
  finiteAction_ode _ _ (static_infinity_green_denominator_ne_zero p ell hell) hf a b x

theorem static_infinity_green_integral_eq_action (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {f : ℝ → ℂ} (hf : Continuous f) {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    (∫ y in a..b, staticInfinityGreen p ell hell x y*f y) =
      finiteAction (staticInfinityLeft p ell hell) (staticInfinityRight p ell hell) f a b x :=
  finiteKernelIntegral_eq_action _ _ hf ha hb

end RWZ
