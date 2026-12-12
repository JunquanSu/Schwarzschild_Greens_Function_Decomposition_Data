import RWZ.QNMFirstCorrectionHorizonPositive
import RWZ.PhysicalQNMExcitationReflected

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

/-- Actual reflected numerator, defined by its original physical W,
with explicit first coefficient and O(1/R) on whole disks. The actual
opposite UHP unit state supplies its sharp O(1/R) error, and the proved
actual Hhat first transfer is consumed. No desired Bhat estimate is input. -/
theorem actual_reflected_numerator_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖PhysicalQNMExcitation.hatB ell hell R s-(correctedHCoordinates ell R s).2‖≤C/R := by
  obtain ⟨Rh,Ch,hRh,hCh,hH⟩ := actual_positive_horizon_coordinates_first ell hell ha
  let CD := 1+8*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell)
  let MH := correctedHBound ell a
  let C := 2*(CD*(MH+Ch)+Ch)
  have hQ : 0≤potentialMass (physicalPotential .axial ell) := integral_nonneg fun x=>abs_nonneg _
  have hCD : 0<CD := by dsimp [CD];positivity
  have hMH : 0≤MH := corrected_H_bound_nonneg ell a
  refine ⟨max Rh (max (PhysicalIncidenceProjector.threshold .axial ell a) 1),C,
    hRh.trans_le (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro R hR s hs
  have hRhR : Rh≤R := (le_max_left _ _).trans hR
  have hRj : PhysicalIncidenceProjector.threshold .axial ell a≤R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := zero_lt_one.trans_le hR1
  have him : |s.im|≤a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hD : ‖PhysicalQNMExcitation.oppositeCoordinates ell R s-((1,0):RadialState)‖≤CD*(1/R) := by
    calc
      _ ≤ (8*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell))/R :=
        PhysicalQNMExcitation.opposite_coordinate_error ell hell ha hRj hs
      _ ≤ CD/R := div_le_div_of_nonneg_right (by dsimp [CD];linarith) hRp.le
      _ = CD*(1/R) := by ring
  have hH' : ‖PhysicalIncidenceN1.positiveCoordinates ell hell R s-correctedHCoordinates ell R s‖≤Ch*(1/R) := by
    simpa only [div_eq_mul_inv,one_mul] using hH R hRhR s hs
  have hb := PhysicalIncidenceN1.det_error (ε:=1/R) (CH:=CD) (CU:=Ch) (MH:=1) (MU:=MH)
    (by positivity) ((div_le_one hRp).mpr hR1) hCD.le hCh.le (by norm_num)
    hD hH' (by norm_num [Prod.norm_def]) (corrected_horizon_target_bound ell hR1 him)
  have hs0 := (PhysicalIncidenceProjector.disk_domain .axial ell ha hRj
    (by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs)).2.2.2.1
  rw [PhysicalQNMExcitation.hatB_determinant ell hell R hs0]
  simpa only [horizonStateDet,Prod.fst,Prod.snd,one_mul,zero_mul,sub_zero,C,div_eq_mul_inv,one_mul] using hb

end RWZ.QNMFirstCorrection
