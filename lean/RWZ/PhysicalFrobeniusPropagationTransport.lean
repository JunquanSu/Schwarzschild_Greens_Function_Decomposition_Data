import RWZ.PhysicalFrobeniusPropagationAnalytic

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 800000

theorem physical_radial_propagator_even (V : ℝ → ℝ) (s : ℂ) (a X : ℝ) :
    physicalRadialPropagator V (-s) a X = physicalRadialPropagator V s a X := by
  have he : radialStateGenerator V a (-s) = radialStateGenerator V a s := by
    funext t
    simp only [radialStateGenerator,neg_sq]
  simp only [physicalRadialPropagator,he]

/-- Every existing global classical physical solution is reproduced by the
constructed finite-interval state map. Only its ODE and initial state enter. -/
theorem physical_radial_propagator_reproduces {V : ℝ → ℝ} (hV : Continuous V)
    (s : ℂ) (a : ℝ) {f : ℝ → ℂ}
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hff : ∀ X, HasDerivAt (deriv f) ((s^2+(V X:ℂ))*f X) X) (X : ℝ) :
    physicalRadialPropagator V s a X (f a,deriv f a) = (f X,deriv f X) := by
  let P := fun X => physicalRadialPropagator V s a X (f a,deriv f a)
  let F := fun X => (P X).1
  have hP (Y : ℝ) := physical_radial_propagator_derivative hV s a Y (f a,deriv f a)
  have hF (Y : ℝ) : HasDerivAt F (P Y).2 Y := (hP Y).fst
  have hFd : deriv F = fun Y => (P Y).2 := funext (fun Y => (hF Y).deriv)
  have hFdd (Y : ℝ) : HasDerivAt (deriv F) ((s^2+(V Y:ℂ))*F Y) Y := by
    rw [hFd]
    exact (hP Y).snd
  have hinit : P a = (f a,deriv f a) := by
    simp [P,physical_radial_propagator_initial]
  have he : F = f := complex_scalar_ode_initial_unique (by fun_prop)
    (fun Y => (hF Y).differentiableAt.hasDerivAt) hFdd hf hff a
    (congrArg Prod.fst hinit) (by rw [hFd]; exact congrArg Prod.snd hinit)
  apply Prod.ext
  · exact congrFun he X
  · rw [←congrFun hFd X,he]

theorem physical_radial_propagator_columns (V : ℝ → ℝ) (s : ℂ) (a X : ℝ) (u v : ℂ) :
    physicalRadialPropagator V s a X (u,v) =
      u • physicalRadialPropagator V s a X (1,0)+
      v • physicalRadialPropagator V s a X (0,1) := by
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  simp

/-- Linear analytic state action transports componentwise meromorphy. -/
theorem physical_radial_propagator_meromorphic {V : ℝ → ℝ} (hV : Continuous V)
    (a X : ℝ) {f g : ℂ → ℂ} (s0 : ℂ)
    (hf : MeromorphicAt f s0) (hg : MeromorphicAt g s0) :
    MeromorphicAt (fun s => (physicalRadialPropagator V s a X (f s,g s)).1) s0 ∧
    MeromorphicAt (fun s => (physicalRadialPropagator V s a X (f s,g s)).2) s0 := by
  have hP := physical_radial_propagator_entire hV a X
  have hc (v : RadialState) : Differentiable ℂ (fun s => physicalRadialPropagator V s a X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  have h11 := ((hc (1,0)).fst.analyticAt s0).meromorphicAt
  have h12 := ((hc (0,1)).fst.analyticAt s0).meromorphicAt
  have h21 := ((hc (1,0)).snd.analyticAt s0).meromorphicAt
  have h22 := ((hc (0,1)).snd.analyticAt s0).meromorphicAt
  constructor
  · have h := (hf.mul' h11).add' (hg.mul' h12)
    have heq : (fun s => (physicalRadialPropagator V s a X (f s,g s)).1) =
        (fun s => f s*(physicalRadialPropagator V s a X (1,0)).1+
          g s*(physicalRadialPropagator V s a X (0,1)).1) := by
      funext s
      rw [physical_radial_propagator_columns]
      rfl
    rw [heq]
    exact h
  · have h := (hf.mul' h21).add' (hg.mul' h22)
    have heq : (fun s => (physicalRadialPropagator V s a X (f s,g s)).2) =
        (fun s => f s*(physicalRadialPropagator V s a X (1,0)).2+
          g s*(physicalRadialPropagator V s a X (0,1)).2) := by
      funext s
      rw [physical_radial_propagator_columns]
      rfl
    rw [heq]
    exact h

/-- No continuation or residue conclusion is a premise: this generic linear
transport consumes the proved initial-state residue limit and the actual
entire propagator, and produces the residue at any finite real observer. -/
theorem physical_radial_propagator_residue_transport {V : ℝ → ℝ} (hV : Continuous V)
    (a X : ℝ) {f : ℂ → RadialState} (s0 : ℂ) (v : RadialState)
    (hv : Tendsto (fun s : ℂ => (s-s0) • f s) (𝓝[≠] s0) (𝓝 v)) :
    Tendsto (fun s : ℂ => (s-s0) • physicalRadialPropagator V s a X (f s))
      (𝓝[≠] s0) (𝓝 (physicalRadialPropagator V s0 a X v)) := by
  have hP := ((physical_radial_propagator_entire hV a X).continuous.tendsto s0).mono_left
    (nhdsWithin_le_nhds (s := {s0}ᶜ))
  have hc : Continuous (fun p : (RadialState →L[ℂ] RadialState) × RadialState => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := (hc.tendsto (physicalRadialPropagator V s0 a X,v)).comp (hP.prodMk_nhds hv)
  change Tendsto (fun s : ℂ => physicalRadialPropagator V s a X ((s-s0) • f s))
    (𝓝[≠] s0) (𝓝 (physicalRadialPropagator V s0 a X v)) at h
  convert h using 1
  funext s
  exact (map_smul (physicalRadialPropagator V s a X) (s-s0) (f s)).symm

end RWZ
