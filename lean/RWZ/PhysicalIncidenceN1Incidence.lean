import RWZ.PhysicalIncidenceN1Transport
import Mathlib.Data.Real.Pi.Bounds

namespace RWZ.PhysicalIncidenceN1
open Set Filter Metric GreenKernel
open scoped Topology

noncomputable def upCoordinates (ell : ℕ) (a R : ℝ) (s : ℂ) : RadialState :=
  (ExteriorCriticalReturn.incomingPlane ell a R PhysicalIncidenceDisk.height s,
   ExteriorCriticalReturn.outgoingPlane ell a R PhysicalIncidenceDisk.height s)

theorem return_height : max ExteriorCollar.farHeight (Real.pi+2) < PhysicalIncidenceDisk.height := by
  rw [max_lt_iff]
  dsimp [PhysicalIncidenceDisk.height]
  constructor <;> linarith [ExteriorCollar.far_height_large,Real.pi_lt_four]

theorem incoming_phase (s : ℂ) :
    Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ)))) = (mu s)⁻¹ := by
  rw [mu,horizonFloquetMultiplier,←Complex.exp_neg]
  congr 1
  ring

theorem actual_up_error (ell : ℕ) (hell : 2 ≤ ell) {a : ℝ} (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ a →
      ‖upCoordinates ell a R s-uModel s‖ ≤ C/Real.sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := ExteriorCriticalReturn.actual_right_return_ready ell hell ha return_height
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs
  obtain ⟨h1,h2⟩ := (hb R hR).2.2 s hs
  rw [incoming_phase] at h2
  change max ‖ExteriorCriticalReturn.incomingPlane ell a R PhysicalIncidenceDisk.height s-2*Complex.I/mu s‖
    ‖ExteriorCriticalReturn.outgoingPlane ell a R PhysicalIncidenceDisk.height s-1‖ ≤ _
  exact max_le (by simpa only [div_eq_mul_inv] using h2) h1

/-- Actual normalized Wronskian at the common positive anchor. The UP
collar has second row U_X/(-s), which reverses the wave-coordinate order. -/
theorem actual_wdet (ell : ℕ) (hell : 2 ≤ ell) (a R : ℝ) (s : ℂ) :
    PhysicalIncidenceProjector.hatA .axial ell hell a R 1 s =
      horizonStateDet (positiveCoordinates ell hell R s) (upCoordinates ell a R s) := by
  unfold positiveCoordinates upCoordinates
  rw [horizon_period_leading_inverse_apply]
  simp only [PhysicalIncidenceSmallTransport.normalizedHat,
    PhysicalIncidenceSmallTransport.normalize,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  unfold PhysicalIncidenceProjector.hatA horizonStateDet
    ExteriorCriticalReturn.incomingPlane ExteriorCriticalReturn.outgoingPlane
  dsimp only [Prod.fst,Prod.snd]
  have he := horizon_period_leading_exp_cancel s (1/(R:ℂ))
  have hc : ((1/R:ℝ):ℂ) = 1/(R:ℂ) := by push_cast; rfl
  rw [hc]
  linear_combination
    (-(PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) s).1*
      (ExteriorCollar.collarFamily .axial ell a R PhysicalIncidenceDisk.height 1 s).2/2-
      (PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) s).2/s*
      (ExteriorCollar.collarFamily .axial ell a R PhysicalIncidenceDisk.height 1 s).1/2)*he

/-- ACTUAL plus-bank hatted incidence on the WHOLE high-frequency disk.
HRL, finite physical transport and physical right return are consumed;
no matching, state-bound, gap or nonresonance premise remains. -/
theorem actual_plus_error (ell : ℕ) (hell : 2 ≤ ell) {a : ℝ} (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ a →
      ‖PhysicalIncidenceProjector.hatA .axial ell hell a R 1 s-(1+3*(mu s)⁻¹^2)‖ ≤ C/Real.sqrt R := by
  obtain ⟨Rh,Ch,hRh,hCh,hH⟩ := actual_positive_error ell hell ha
  obtain ⟨Ru,Cu,hRu,hCu,hU⟩ := actual_up_error ell hell ha
  let C := 2*(Ch*(uBound a+Cu)+hBound a*Cu)
  have hMH : 0 ≤ hBound a := by dsimp [hBound,muBound]; positivity
  have hMU : 0 < uBound a := by dsimp [uBound,muBound]; positivity
  refine ⟨max Rh (max Ru 1),C,lt_of_lt_of_le hRh (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  have hrh : Rh ≤ R := (le_max_left _ _).trans hR
  have hru : Ru ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hr1 : 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hsq := rate_control hr1
  have he : 1/Real.sqrt R ≤ 1 := (div_le_one hsq.1).mpr hsq.2.1
  have hh := hH R hrh s hs
  have hu := hU R hru s hs
  have hb := det_error (by positivity : 0 ≤ 1/Real.sqrt R) he hCh.le hCu.le hMH
    (by simpa only [div_eq_mul_inv,one_mul] using hh)
    (by simpa only [div_eq_mul_inv,one_mul] using hu) (model_bounds hs).1 (model_bounds hs).2
  rw [actual_wdet,←model_determinant]
  simpa only [C,div_eq_mul_inv,one_mul] using hb

end RWZ.PhysicalIncidenceN1
