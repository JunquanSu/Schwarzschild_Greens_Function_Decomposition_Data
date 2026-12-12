import RWZ.QNMSharpRadial
import RWZ.QNMFirstCorrectionSelected

namespace RWZ.QNMFirstRadialResidue
open Real Complex Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- The physical negative real coefficient is the actual J1 integral
coefficient in the frozen first-variation theorem. -/
noncomputable def eta (ell : ℕ) (R : ℝ) : ℝ := 1-QNMFirstCorrection.alpha ell/sqrt R
noncomputable def bModel (ell : ℕ) (R : ℝ) (s : ℂ) : ℂ :=
  2*Complex.I*(eta ell R:ℂ)/PhysicalIncidenceN1.mu s
noncomputable def negativeProfile (ell : ℕ) (R : ℝ) (s : ℂ) : ℂ :=
  (PhysicalIncidenceN1.mu s-(PhysicalIncidenceN1.mu s)⁻¹)/(2*Complex.I*(eta ell R:ℂ))
noncomputable def profileValue (ell : ℕ) (R : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  if 0<X then 1 else negativeProfile ell R s
noncomputable def profileState (ell : ℕ) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  if 0<X then (1,-1) else (negativeProfile ell R s,negativeProfile ell R s)
noncomputable def rootState (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X : ℝ) : RadialState :=
  Complex.exp (sPole ell hell n*((|X|:ℝ):ℂ)) •
    (ContinuedUP.value .axial ell 1 (sPole ell hell n) X,
      ContinuedUP.first .axial ell 1 (sPole ell hell n) X/sPole ell hell n)
noncomputable def firstResidueModel (ell : ℕ) (R : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  -QNMFirstCorrection.firstExcitationModel ell R s*profileValue ell R s X*profileValue ell R s Y

theorem eta_cast (ell : ℕ) (R : ℝ) :
    (eta ell R:ℂ)=1-(QNMFirstCorrection.alpha ell:ℂ)/(sqrt R:ℂ) := by
  simp only [eta,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div]

theorem eta_ge_one (ell : ℕ) (hell : 2≤ell) (R : ℝ) : 1≤eta ell R := by
  have hn := QNMFirstCorrection.alpha_negative ell hell
  have hd : QNMFirstCorrection.alpha ell/sqrt R≤0 := div_nonpos_of_nonpos_of_nonneg hn.le (sqrt_nonneg R)
  dsimp [eta]; linarith

theorem eta_pos (ell : ℕ) (hell : 2≤ell) (R : ℝ) : 0<eta ell R := zero_lt_one.trans_le (eta_ge_one ell hell R)

theorem eta_complex_nonzero (ell : ℕ) (hell : 2≤ell) (R : ℝ) : (eta ell R:ℂ)≠0 :=
  Complex.ofReal_ne_zero.mpr (eta_pos ell hell R).ne'

theorem bModel_dictionary (ell : ℕ) (R : ℝ) (s : ℂ) :
    bModel ell R s=(QNMFirstCorrection.correctedHCoordinates ell R s).2 := by
  simp only [bModel,eta_cast,QNMFirstCorrection.correctedHCoordinates,Prod.snd,PhysicalIncidenceN1.mu,
    ←horizon_period_leading_floquet_dictionary,div_eq_mul_inv]

theorem bModel_nonzero (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) : bModel ell R s≠0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (eta_complex_nonzero ell hell R))
    (PhysicalIncidenceN1.mu_nonzero s)

/-- Exact negative profile, with the ACTUAL frequency multiplier. -/
theorem negative_profile_dictionary (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    (bModel ell R s)⁻¹*PhysicalIncidenceProjector.factor s=negativeProfile ell R s := by
  rw [←QNMActualHorizon.target_factor]
  unfold QNMActualHorizon.incomingTarget bModel negativeProfile
  simp only [PhysicalIncidenceN1.mu,←horizon_period_leading_floquet_dictionary]
  field_simp [horizon_period_leading_mu_ne_zero s,eta_complex_nonzero ell hell R,Complex.I_ne_zero]
  ring

theorem profileState_first (ell : ℕ) (R : ℝ) (s : ℂ) (X : ℝ) :
    (profileState ell R s X).1=profileValue ell R s X := by
  unfold profileState profileValue; split_ifs <;> rfl

theorem profileState_rows (ell : ℕ) (R : ℝ) (s : ℂ) {X : ℝ} (hX : X≠0) :
    profileState ell R s X=(profileValue ell R s X,-QNMParityTransfer.spatialSign X*profileValue ell R s X) := by
  by_cases hx : 0<X
  · simp [profileState,profileValue,QNMParityTransfer.spatialSign,hx]
  · have hn : X<0 := lt_of_le_of_ne (le_of_not_gt hx) hX
    simp [profileState,profileValue,QNMParityTransfer.spatialSign,hx,hn]

theorem first_residue_model_explicit (ell : ℕ) (R : ℝ) (s : ℂ) (X Y : ℝ) :
    firstResidueModel ell R s X Y=
      -((eta ell R:ℂ)/(4*(π:ℂ)*s*PhysicalIncidenceN1.mu s))*profileValue ell R s X*profileValue ell R s Y := by
  rw [firstResidueModel,QNMFirstCorrection.firstExcitationModel,←eta_cast]
  simp only [PhysicalIncidenceN1.mu,←horizon_period_leading_floquet_dictionary,div_eq_mul_inv]
  ring

end RWZ.QNMFirstRadialResidue
