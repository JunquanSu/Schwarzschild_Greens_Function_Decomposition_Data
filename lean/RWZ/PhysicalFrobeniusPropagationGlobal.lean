import RWZ.PhysicalFrobeniusPropagationLocalAnalytic

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-- One fixed source point a, shared by all frequencies and resonances.
Assigned field values at poles are not the regularized meromorphic limits. -/
noncomputable def continuedHorizonState (V : ℝ → ℝ) (w : ℕ → ℂ) (a : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  physicalRadialPropagator V s a X (physicalFrobeniusHorizon w s a,physicalFrobeniusHorizonState w s a)

noncomputable def continuedHorizon (V : ℝ → ℝ) (w : ℕ → ℂ) (a : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  (continuedHorizonState V w a s X).1
noncomputable def continuedHorizonDerivative (V : ℝ → ℝ) (w : ℕ → ℂ) (a : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  (continuedHorizonState V w a s X).2

theorem continued_horizon_initial (V : ℝ → ℝ) (w : ℕ → ℂ) (a : ℝ) (s : ℂ) :
    continuedHorizonState V w a s a = (physicalFrobeniusHorizon w s a,physicalFrobeniusHorizonState w s a) := by
  simp [continuedHorizonState,physical_radial_propagator_initial]

theorem continued_horizon_derivative {V : ℝ → ℝ} (hV : Continuous V) (w : ℕ → ℂ) (a : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (continuedHorizon V w a s) (continuedHorizonDerivative V w a s X) X :=
  (physical_radial_propagator_derivative hV s a X
    (physicalFrobeniusHorizon w s a,physicalFrobeniusHorizonState w s a)).fst

theorem continued_horizon_state_derivative {V : ℝ → ℝ} (hV : Continuous V) (w : ℕ → ℂ) (a : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (continuedHorizonDerivative V w a s)
      ((s^2+(V X:ℂ))*continuedHorizon V w a s X) X :=
  (physical_radial_propagator_derivative hV s a X
    (physicalFrobeniusHorizon w s a,physicalFrobeniusHorizonState w s a)).snd

theorem continued_horizon_second_derivative {V : ℝ → ℝ} (hV : Continuous V)
    (w : ℕ → ℂ) (a : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (deriv (continuedHorizon V w a s))
      ((s^2+(V X:ℂ))*continuedHorizon V w a s X) X := by
  have he : deriv (continuedHorizon V w a s) = continuedHorizonDerivative V w a s :=
    funext (fun Y => (continued_horizon_derivative hV w a s Y).deriv)
  rw [he]
  exact continued_horizon_state_derivative hV w a s X

/-- The global construction agrees with the original actual analytic patch.
No upper-half-plane or mass threshold is used in this IVP comparison. -/
theorem continued_horizon_eq_patch {V : ℝ → ℝ} (hV : Continuous V) (w : ℕ → ℂ)
    (a M : ℝ) (ha : a < M) (s : ℂ) (hw0 : w 0 = 0)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hdom : ∀ X < M, R*Real.exp X < 1)
    (hsource : ∀ X < M, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    EqOn (continuedHorizon V w a s) (fun X : ℝ => physicalFrobeniusHorizon w s X) (Iio M) := by
  let f := fun X : ℝ => physicalFrobeniusHorizon w s X
  let J := fun X : ℝ => physicalFrobeniusHorizonState w s X
  have hdx (X : ℝ) (hX : X < M) : R*‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using hdom X hX
  have hf (X : ℝ) (hX : X < M) : HasDerivAt f (J X) X :=
    (physical_frobenius_horizon_derivative w s X hC hR hw (hdx X hX)).comp_ofReal
  have hJ (X : ℝ) (hX : X < M) : HasDerivAt J ((s^2+(V X:ℂ))*f X) X := by
    have h := (physical_frobenius_horizon_state_derivative w s X hw0 hs hC hR hw (hdx X hX)).comp_ofReal
    rwa [hsource X hX] at h
  apply complex_scalar_ode_initial_unique_left (by fun_prop) M
    (fun X _ => (continued_horizon_derivative hV w a s X).differentiableAt.hasDerivAt)
    (fun X _ => continued_horizon_second_derivative hV w a s X)
    (fun X hX => (hf X hX).differentiableAt.hasDerivAt) ?_ a ha
  · exact congrArg Prod.fst (continued_horizon_initial V w a s)
  · rw [(continued_horizon_derivative hV w a s a).deriv,(hf a ha).deriv]
    exact congrArg Prod.snd (continued_horizon_initial V w a s)
  · intro X hX
    apply (hJ X hX).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact (hf Y hY).deriv

theorem continued_horizon_meromorphic {V : ℝ → ℝ} (hV : Continuous V)
    (w : ℕ → ℂ) (a : ℝ) (N : ℕ) (hw0 : w 0 = 0) (hN : 0 < N)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (ha : R*Real.exp a < 1) (X : ℝ) :
    MeromorphicAt (fun s => continuedHorizon V w a s X) (-(N:ℂ)/2) ∧
    MeromorphicAt (fun s => continuedHorizonDerivative V w a s X) (-(N:ℂ)/2) := by
  have hx : R*‖-Complex.exp (a:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using ha
  exact physical_radial_propagator_meromorphic hV a X _
    (physical_frobenius_horizon_meromorphic w N a hw0 hN hC hR hw hx)
    (frobenius_horizon_state_meromorphic w N a hw0 hN hC hR hw hx)

/-- Every finite real observer and EVERY N>0, with the same source point a.
The companion is the constructed global positive canonical solution; no
Volterra smallness or desired residue conclusion is a premise. -/
theorem continued_horizon_state_residue {V : ℝ → ℝ} (hV : Continuous V)
    (w : ℕ → ℂ) (a : ℝ) (N : ℕ) (hw0 : w 0 = 0) (hN : 0 < N)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (ha : R*Real.exp a < 1) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2) • continuedHorizonState V w a s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue w N • continuedHorizonState V w a ((N:ℂ)/2) X)) := by
  have hx : R*‖-Complex.exp (a:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using ha
  have h0 := physical_frobenius_horizon_residue w N a hw0 hN hC hR hw hx
  have h1 := frobenius_horizon_state_residue w N a hw0 hN hC hR hw hx
  have hv : Tendsto (fun s : ℂ => (s-(-(N:ℂ)/2)) •
        (physicalFrobeniusHorizon w s a,physicalFrobeniusHorizonState w s a))
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue w N •
        (physicalFrobeniusHorizon w ((N:ℂ)/2) a,physicalFrobeniusHorizonState w ((N:ℂ)/2) a))) := by
    convert h0.prodMk_nhds h1 using 1 <;> simp [Prod.smul_mk,smul_eq_mul,neg_div]
  have ht := physical_radial_propagator_residue_transport hV a X _ _ hv
  have he : physicalRadialPropagator V (-(N:ℂ)/2) a X = physicalRadialPropagator V ((N:ℂ)/2) a X := by
    rw [neg_div,physical_radial_propagator_even]
  rw [he,map_smul] at ht
  simpa only [continuedHorizonState,neg_div,sub_neg_eq_add] using ht

theorem continued_horizon_residue {V : ℝ → ℝ} (hV : Continuous V)
    (w : ℕ → ℂ) (a : ℝ) (N : ℕ) (hw0 : w 0 = 0) (hN : 0 < N)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (ha : R*Real.exp a < 1) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*continuedHorizon V w a s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue w N*continuedHorizon V w a ((N:ℂ)/2) X)) := by
  have ht := continued_horizon_state_residue hV w a N hw0 hN hC hR hw ha X
  have h := (continuous_fst.tendsto (physicalSourceResidue w N • continuedHorizonState V w a ((N:ℂ)/2) X)).comp ht
  simpa only [Function.comp_apply,Prod.smul_fst,smul_eq_mul,continuedHorizon] using h

end RWZ
