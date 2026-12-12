import RWZ.ActualUPCriticalTransfer

namespace RWZ
open Real Complex Set Filter ExteriorMatchingEndpoint Metric
open scoped Topology

noncomputable def actualUPCriticalPlaneState (z : ℂ) : RadialState :=
  (Complex.exp (-z)+2*Complex.I*Complex.exp z,
    -Complex.exp (-z)+2*Complex.I*Complex.exp z)

noncomputable def actualUPCriticalPlaneConstant : ℝ :=
  486*Real.exp 2*‖besselSecondUnitConstant⁻¹‖

theorem actual_UP_critical_terminal_model {a R : ℝ} {s : ℂ} (ha : 0≤a)
    (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ‖actualUPCriticalBesselState s R (sqrt R)-
      actualUPCriticalPlaneState (criticalCollarScaled s R (sqrt R))‖≤
        actualUPCriticalPlaneConstant/sqrt R := by
  have h0 := bessel_affine_frame_disk_endpoint_plane false false ha hR hs
  have h1 := bessel_affine_frame_disk_endpoint_plane true false ha hR hs
  simp only [besselAffineFrameEndpointTime,Bool.false_eq_true,if_true,if_false,
    besselFramePerturbationRow] at h0 h1
  unfold actualUPCriticalBesselState actualUPCriticalModelCoordinates actualUPCriticalPlaneState
  rw [bessel_frame_perturbation_frame_apply]
  change max
    ‖besselFramePerturbationColumn false (criticalCollarScaled s R (sqrt R))*(2*Complex.I)+
      besselFramePerturbationColumn true (criticalCollarScaled s R (sqrt R))*(-1)-
      (Complex.exp (-criticalCollarScaled s R (sqrt R))+2*Complex.I*Complex.exp (criticalCollarScaled s R (sqrt R)))‖
    ‖besselFramePerturbationFirst false (criticalCollarScaled s R (sqrt R))*(2*Complex.I)+
      besselFramePerturbationFirst true (criticalCollarScaled s R (sqrt R))*(-1)-
      (-Complex.exp (-criticalCollarScaled s R (sqrt R))+2*Complex.I*Complex.exp (criticalCollarScaled s R (sqrt R)))‖≤_
  apply max_le
  · convert h0 using 1
    congr 1
    rw [critical_collar_bessel_coordinate]
    ring
  · convert h1 using 1
    congr 1
    rw [critical_collar_bessel_coordinate]
    ring

/-- Actual selected UP, BOTH terminal rows and whole-disk analyticity.
The critical coefficient 2i is derived, not fitted or a selection premise. -/
theorem actual_UP_critical_terminal (ell : ℕ) (hell : 2≤ell)
    {a B : ℝ} (ha : 0<a) (hB : max ExteriorCollar.farHeight (Real.pi+2)<B) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ (R : ℝ), R0≤R →
      AnalyticOnNhd ℂ (fun s => transferState ell a R B s (sqrt R)) (closedBall (-(R:ℂ)) a) ∧
      ∀ (s : ℂ), ‖s+(R:ℂ)‖≤a →
        ‖transferState ell a R B s (sqrt R)-
          actualUPCriticalPlaneState (criticalCollarScaled s R (sqrt R))‖≤C/sqrt R := by
  obtain ⟨Ra,Ca,hRa,hCa,he⟩ := actual_UP_critical_bessel_error ell hell ha hB
  let C := Ca+actualUPCriticalPlaneConstant
  have hK : 0≤actualUPCriticalPlaneConstant := by unfold actualUPCriticalPlaneConstant; positivity
  refine ⟨max Ra (max (8*(a+1)) (besselAffineFrameDiskCutoff a)),C,
    lt_of_lt_of_le hRa (le_max_left _ _),by dsimp [C]; linarith,?_⟩
  intro R hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have h8 : 8*(a+1)≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  refine ⟨transfer_state_analytic ell hell ha h8 (lt_of_le_of_lt (le_max_left _ _) hB) _,?_⟩
  intro s hs
  have hwin : sqrt R∈Icc (-sqrt R) (sqrt R) := ⟨by linarith [sqrt_nonneg R],le_rfl⟩
  have hactual := he R ((le_max_left _ _).trans hR) s hs (sqrt R) hwin
  have hmodel := actual_UP_critical_terminal_model ha.le hRg hs
  rw [show transferState ell a R B s (sqrt R)-actualUPCriticalPlaneState (criticalCollarScaled s R (sqrt R)) =
    (transferState ell a R B s (sqrt R)-actualUPCriticalBesselState s R (sqrt R))+
      (actualUPCriticalBesselState s R (sqrt R)-actualUPCriticalPlaneState (criticalCollarScaled s R (sqrt R))) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hactual hmodel).trans_eq (by dsimp [C]; ring))

/-- The same terminal estimate for the actual specified outgoing bank,
with its critical phase and spatial derivative normalization displayed. -/
theorem actual_UP_critical_physical_bank_terminal (ell : ℕ) (hell : 2≤ell)
    {a B : ℝ} (ha : 0<a) (hB : max ExteriorCollar.farHeight (Real.pi+2)<B) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ (R : ℝ), R0≤R →
      ∀ (s : ℂ), ‖s+(R:ℂ)‖≤a → 0≤(ExteriorJost.damping s 1).re →
        ‖(Complex.exp (s*(Complex.I*(Real.pi:ℂ)))*
            ExteriorJost.spatialJost .axial ell 1 s (criticalCollarPoint R (sqrt R)),
           Complex.exp (s*(Complex.I*(Real.pi:ℂ)))*
            deriv (ExteriorJost.spatialJost .axial ell 1 s) (criticalCollarPoint R (sqrt R))/s)-
          actualUPCriticalPlaneState (criticalCollarScaled s R (sqrt R))‖≤C/sqrt R := by
  obtain ⟨Rt,C,hRt,hC,ht⟩ := actual_UP_critical_terminal ell hell ha hB
  refine ⟨max Rt (8*(a+1)),C,lt_of_lt_of_le hRt (le_max_left _ _),hC,?_⟩
  intro R hR s hs hd
  have hRtR : Rt≤R := (le_max_left _ _).trans hR
  have h8 : 8*(a+1)≤R := (le_max_right _ _).trans hR
  have hRp : 0<R := hRt.trans_le hRtR
  have hBπ : Real.pi+2<B := lt_of_le_of_lt (le_max_right _ _) hB
  have hT : 0≤transferTime R B (sqrt R) := by
    unfold transferTime
    exact add_nonneg (by linarith only [hBπ]) (div_nonneg (sqrt_nonneg R) hRp.le)
  have hbank := transfer_state_physical_bank ell hell ha h8
    (lt_of_le_of_lt (le_max_left _ _) hB) hs hd hT
  rw [fixed_collar_MAIN_dictionary] at hbank
  have he := (ht R hRtR).2 s hs
  rwa [hbank] at he

end RWZ
