import RWZ.CriticalCollarBesselConsumerAction
import RWZ.ExteriorMatchingEndpointPhysicalReady

namespace RWZ
open Real Complex Set Filter ExteriorMatchingEndpoint
open scoped Topology

noncomputable def actualUPCriticalModelCoordinates : RadialState := (2*Complex.I,-1)

noncomputable def actualUPCriticalBesselState (s : ℂ) (R t : ℝ) : RadialState :=
  besselFramePerturbationFrame (criticalCollarScaled s R t) actualUPCriticalModelCoordinates

theorem actual_UP_critical_model_norm : ‖actualUPCriticalModelCoordinates‖=2 := by
  norm_num [actualUPCriticalModelCoordinates,Prod.norm_def,norm_mul]

theorem actual_UP_critical_constructor_dictionary (ell : ℕ) (a R B : ℝ) (s : ℂ) (t : ℝ) :
    besselAffineFrameDiskPropagator s R (criticalCollarCoefficient ell s R) t
      (physicalInitialCoordinates ell a R B s)=physicalAffineConstructor ell a R B s t := by
  rfl

private theorem linear_coordinate_error (A F : RadialState →L[ℂ] RadialState)
    (v c : RadialState) :
    ‖A v-F c‖≤‖A-F‖*‖v‖+‖F‖*‖v-c‖ := by
  have he : A v-F c=(A-F) v+F (v-c) := by
    rw [ContinuousLinearMap.sub_apply,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.le_opNorm _ _))

/-- Actual physical UP state, actual source coefficient and actual initial
coordinates. No desired physical entry/solution error is assumed. -/
theorem actual_UP_critical_bessel_error (ell : ℕ) (hell : 2≤ell)
    {a B : ℝ} (ha : 0<a) (hB : max ExteriorCollar.farHeight (Real.pi+2)<B) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ (R : ℝ), R0≤R →
      ∀ (s : ℂ), ‖s+(R:ℂ)‖≤a → ∀ t ∈ Icc (-sqrt R) (sqrt R),
        ‖transferState ell a R B s t-actualUPCriticalBesselState s R t‖≤C/sqrt R := by
  obtain ⟨Ro,Co,hRo,hCo,hop⟩ := critical_collar_bessel_actual_error ell hell ha.le
  obtain ⟨Ri,Ci,hRi,hCi,hinit⟩ := physical_initial_coordinates_error ell hell ha hB
  let C := Co*(Ci+2)+2*besselAffineFrameBound*Ci
  have hFpos : 0<besselAffineFrameBound := lt_of_lt_of_le zero_lt_one bessel_affine_frame_bound_spec.1
  refine ⟨max Ro (max Ri (besselAffineFrameDiskCutoff a)),C,
    lt_of_lt_of_le hRo (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR s hs t ht
  have hRoR : Ro≤R := (le_max_left _ _).trans hR
  have hRiR : Ri≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR1 := (bessel_affine_frame_cutoff_scalar ha.le hRg).1
  have hS : 1≤sqrt R := by simpa using sqrt_le_sqrt hR1
  let v := physicalInitialCoordinates ell a R B s
  let c := actualUPCriticalModelCoordinates
  let A := besselAffineFrameDiskPropagator s R (criticalCollarCoefficient ell s R) t
  let F := besselFramePerturbationFrame (criticalCollarScaled s R t)
  have hiv : ‖v-c‖≤Ci/sqrt R := hinit R s hRiR hs
  have hnv : ‖v‖≤Ci+2 := by
    have he : v=(v-c)+c := by abel
    calc
      ‖v‖=‖(v-c)+c‖ := congrArg norm he
      _≤‖v-c‖+‖c‖ := norm_add_le _ _
      _≤Ci/sqrt R+2 := add_le_add hiv (by rw [actual_UP_critical_model_norm])
      _≤Ci+2 := add_le_add_right (div_le_self hCi.le hS) 2
  have hA : ‖A-F‖≤Co/sqrt R := hop R hRoR s hs t ht
  have hz : BesselAffineFrameStrip (criticalCollarScaled s R t) := by
    rw [critical_collar_bessel_coordinate]
    exact bessel_affine_frame_disk_strip ha.le hRg hs (abs_le.mpr ht)
  have hF : ‖F‖≤2*besselAffineFrameBound := (bessel_affine_frame_operator_bounds hz).1
  have herr := (linear_coordinate_error A F v c).trans
    (add_le_add (mul_le_mul hA hnv (norm_nonneg _) (by positivity))
      (mul_le_mul hF hiv (norm_nonneg _) (by positivity)))
  have hphysical : A v=transferState ell a R B s t := by
    change besselAffineFrameDiskPropagator s R (criticalCollarCoefficient ell s R) t
      (physicalInitialCoordinates ell a R B s)=_
    rw [actual_UP_critical_constructor_dictionary]
    exact physical_affine_constructor_eq ell hell ha.le hRg hs ht
  rw [hphysical] at herr
  exact herr.trans_eq (by dsimp [C]; ring)

end RWZ
