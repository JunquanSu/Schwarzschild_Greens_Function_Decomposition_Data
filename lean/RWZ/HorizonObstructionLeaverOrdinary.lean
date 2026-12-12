import RWZ.HorizonObstructionLeaverLambert
import RWZ.HorizonObstructionLeaverTaylor

namespace RWZ.HorizonObstructionLeaver
open Complex Filter
open scoped Topology

/-- Differentiate the actual first Euler row locally; no differentiation
of a remainder estimate or assumed nonresonance is used. -/
theorem euler_to_ordinary {f g Q : ℂ → ℂ} (N : ℕ) (hf : AnalyticAt ℂ f 0)
    (h1 : ∀ᶠ z in 𝓝 (0:ℂ),z*deriv f z=g z)
    (h2 : ∀ᶠ z in 𝓝 (0:ℂ),z*deriv g z-(N:ℂ)*g z=Q z*f z) :
    ∀ᶠ z in 𝓝 (0:ℂ),z^2*deriv (deriv f) z+(1-(N:ℂ))*z*deriv f z-Q z*f z=0 := by
  have heq : (fun z => z*deriv f z) =ᶠ[𝓝 (0:ℂ)] g := h1
  filter_upwards [h1,heq.deriv,h2,hf.eventually_analyticAt] with z h1z hdz h2z hfz
  have hd := ((hasDerivAt_id z).mul hfz.deriv.differentiableAt.hasDerivAt).deriv
  change deriv (fun y => y*deriv f y) z=1*deriv f z+z*deriv (deriv f) z at hd
  rw [hd] at hdz
  linear_combination z*hdz+h2z-(N:ℂ)*h1z

noncomputable def actualEnvelope (L : ℝ) (N : ℕ) : ℂ → ℂ :=
  physicalFrobeniusSum (physicalRWCoeff L) (-(N:ℂ)/2)

@[simp] theorem actualEnvelope_zero (L : ℝ) (N : ℕ) : actualEnvelope L N 0=1 := by
  have h := (physical_frobenius_unit_state (physicalRWCoeff L) (-(N:ℂ)/2)).1
  simpa only [actualEnvelope,physicalFrobeniusEulerSum,physicalFrobeniusSum,pow_zero,one_mul] using h

theorem actualEnvelope_analytic (L : ℝ) (N : ℕ) : AnalyticAt ℂ (actualEnvelope L N) 0 :=
  physical_rw_frobenius_analytic L _

theorem actual_zero_residue_ordinary (L : ℝ) (N : ℕ) (hN : 0<N)
    (hz : physicalFrobeniusResidue (physicalRWCoeff L) N=0) :
    ∀ᶠ z in 𝓝 (0:ℂ),z^2*deriv (deriv (actualEnvelope L N)) z+
      (1-(N:ℂ))*z*deriv (actualEnvelope L N) z-physicalComplexRW L z*actualEnvelope L N z=0 := by
  obtain ⟨r,hr,h⟩ := actual_RW_zero_residue_system L N hN hz
  have hb : ∀ᶠ z in 𝓝 (0:ℂ),‖z‖<r :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hr)
  have he : physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 0=actualEnvelope L N := by
    funext z
    simp only [physicalFrobeniusEulerSum,actualEnvelope,physicalFrobeniusSum,pow_zero,one_mul]
  have hs : ∀ᶠ z in 𝓝 (0:ℂ),
      z*deriv (actualEnvelope L N) z=physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 1 z ∧
      z*deriv (physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 1) z-
        (N:ℂ)*physicalFrobeniusEulerSum (physicalRWCoeff L) (-(N:ℂ)/2) 1 z=
          physicalComplexRW L z*actualEnvelope L N z := by
    filter_upwards [hb] with z hz
    have hh := h z hz
    rw [he] at hh
    exact hh
  exact euler_to_ordinary N (actualEnvelope_analytic L N) (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

noncomputable def pulledValue (f : ℂ → ℂ) (u : ℂ) := f (horizonCoordinate u)
noncomputable def pulledFirst (f : ℂ → ℂ) (u : ℂ) :=
  deriv f (horizonCoordinate u)*(-Complex.exp (1+u)*(1+u))
noncomputable def pulledSecond (f : ℂ → ℂ) (u : ℂ) :=
  deriv (deriv f) (horizonCoordinate u)*(-Complex.exp (1+u)*(1+u))^2+
    deriv f (horizonCoordinate u)*(-Complex.exp (1+u)*(u+2))

theorem pulledValue_hasDeriv {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f (horizonCoordinate u)) :
    HasDerivAt (pulledValue f) (pulledFirst f u) u := by
  exact hf.differentiableAt.hasDerivAt.comp u (horizonCoordinate_hasDeriv u)

theorem pulledFirst_hasDeriv {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f (horizonCoordinate u)) :
    HasDerivAt (pulledFirst f) (pulledSecond f u) u := by
  have hd := (hf.deriv.differentiableAt.hasDerivAt.comp u (horizonCoordinate_hasDeriv u)).mul
    (horizonCoordinate_first_hasDeriv u)
  apply hd.congr_deriv
  unfold pulledSecond
  simp only [Function.comp_apply]
  ring

theorem pulled_operator (L : ℝ) (N : ℕ) (f : ℂ → ℂ) (u : ℂ) (hu : 1+u≠0) :
    rwEnvelopeResidual L N u (pulledValue f u) (pulledFirst f u) (pulledSecond f u)=
      (horizonCoordinate u)^2*deriv (deriv f) (horizonCoordinate u)+
        (1-(N:ℂ))*horizonCoordinate u*deriv f (horizonCoordinate u)-
          complexRWPotential L (1+u)*f (horizonCoordinate u) := by
  unfold rwEnvelopeResidual pulledValue pulledFirst pulledSecond horizonCoordinate
  field_simp (disch := simp [hu]) [hu]
  ring

theorem actual_pulled_ode (L : ℝ) (N : ℕ) (hN : 0<N)
    (hz : physicalFrobeniusResidue (physicalRWCoeff L) N=0) :
    ∀ᶠ u in 𝓝 (0:ℂ),rwEnvelopeResidual L N u (pulledValue (actualEnvelope L N) u)
      (pulledFirst (actualEnvelope L N) u) (pulledSecond (actualEnvelope L N) u)=0 := by
  have ht : Tendsto horizonCoordinate (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using (horizonCoordinate_analytic 0).continuousAt.tendsto
  have hne : ∀ᶠ u in 𝓝 (0:ℂ),1+u≠0 := by
    exact (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds (by norm_num)
  filter_upwards [ht.eventually (actual_zero_residue_ordinary L N hN hz),
    actual_RW_coordinate_eventually L,hne] with u hu hq hne
  rw [pulled_operator L N _ u hne,←hq]
  exact hu

end RWZ.HorizonObstructionLeaver
