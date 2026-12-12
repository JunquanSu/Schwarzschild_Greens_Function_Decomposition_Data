import RWZ.QNMFirstCorrectionReturnMass
import RWZ.ExteriorCriticalReturnEndpoint

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint ExteriorCriticalReturn
open scoped Topology

noncomputable def fixedReturnCoordinates (ell : ℕ) (a R : ℝ) (s : ℂ) (δ t : ℝ) : RadialState :=
  planeCoordinates (affineBesselPoint s R (δ*R)+returnK s*(t:ℂ))
    (criticalState ell a R farHeight s δ t)

theorem fixed_return_initial (ell : ℕ) (a : ℝ) {R : ℝ} (hR : 0<R) (s : ℂ) (δ : ℝ) :
    criticalState ell a R farHeight s δ 0=transferState ell a R farHeight s (δ*R) := by
  have ht : returnTime farHeight δ 0=transferTime R farHeight (δ*R) := by
    unfold returnTime transferTime
    field_simp
  unfold criticalState returnState
  rw [ht]
  apply Prod.ext <;> simp only [transferState,Prod.smul_mk,smul_eq_mul,Prod.fst,Prod.snd] <;> ring

theorem plane_coordinates_corrected_model (ell : ℕ) (R : ℝ) (z : ℂ) :
    planeCoordinates z (horizonCriticalTransferLeadingFrame false z (correctedUPSeed ell R))=
      (1,2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ)) := by
  rw [corrected_UP_end_exact]
  unfold planeCoordinates
  rw [Complex.exp_neg]
  apply Prod.ext <;> dsimp only <;> field_simp [Complex.exp_ne_zero z] <;> ring

theorem fixed_return_mode_difference (ell : ℕ) (a R : ℝ) (s : ℂ) (δ t : ℝ) :
    let z := affineBesselPoint s R (δ*R)
    let q := fun u=>(returnState ell a R farHeight s δ u).1
    let p := fun u=>(returnState ell a R farHeight s δ u).2
    let E := Complex.exp (s*(I*(π:ℂ)))
    fixedReturnCoordinates ell a R s δ t-fixedReturnCoordinates ell a R s δ 0=
      (E*Complex.exp z*(minusMode (returnK s) q p t-(q 0-p 0))/2,
       E*Complex.exp (-z)*(plusMode (returnK s) q p t-(q 0+p 0))/2) := by
  dsimp only
  unfold fixedReturnCoordinates criticalState
  simp only [planeCoordinates,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Complex.ofReal_zero,mul_zero,add_zero,Prod.fst_sub,Prod.snd_sub]
  rw [Complex.exp_add,show -(affineBesselPoint s R (δ*R)+returnK s*(t:ℂ))=
    -affineBesselPoint s R (δ*R)+(-returnK s)*(t:ℂ) by ring,Complex.exp_add]
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd,plusMode,minusMode,neg_mul] <;> ring

theorem fixed_return_coordinate_variation (ell : ℕ) (hell : 2≤ell)
    {a δ : ℝ} (ha : 0<a) (hδ : 0<δ) (hδπ : δ≤π) (hδa : 8*(a+1)*δ≤1) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,besselAffineFrameDiskCutoff a≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖fixedReturnCoordinates ell a R s δ (π-δ)-fixedReturnCoordinates ell a R s δ 0‖≤C/R := by
  have hB : max ExteriorCollar.farHeight π<farHeight := by
    unfold farHeight
    exact lt_of_le_of_lt (max_le_max le_rfl (by linarith)) (lt_add_one _)
  obtain ⟨Cm,hCm,hm⟩ := actual_fixed_return_mode_errors ell hell ha hB hδ hδπ
  let C := Real.exp (π*a)*Real.exp 2*Cm/2
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro R hR s hs
  have hRp : 0<R := zero_lt_one.trans_le (bessel_affine_frame_cutoff_scalar ha.le hR).1
  let z := affineBesselPoint s R (δ*R)
  let E := Complex.exp (s*(I*(π:ℂ)))
  have he : ‖E‖≤Real.exp (π*a) := return_critical_phase_bound hs
  have hstrip : BesselAffineFrameStrip z := by
    simpa only [←bessel_affine_frame_disk_point_affine,affineBesselPoint,besselAffineFrameDiskPoint,z] using
      long_path_strip ha.le hR hs hδ.le hδa (δ*R)
        (show δ*R∈window δ R from ⟨by nlinarith only [hδ,hRp],le_rfl⟩)
  have hphase : ‖Complex.exp z‖≤Real.exp 2 ∧ ‖Complex.exp (-z)‖≤Real.exp 2 := by
    constructor
    · rw [Complex.norm_exp];exact Real.exp_le_exp.mpr (by linarith only [hstrip.2])
    · rw [Complex.norm_exp,Complex.neg_re];exact Real.exp_le_exp.mpr (by linarith only [hstrip.1])
  have hmode := hm R s (geometry_cutoff_eight ha.le hR) hs
  rw [fixed_return_mode_difference,Prod.norm_def]
  have bound (p m : ℂ) (hp : ‖p‖≤Real.exp 2) (hm : ‖m‖≤Cm/R) : ‖E*p*m/2‖≤C/R := by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul he hp (norm_nonneg _) (Real.exp_pos _).le) hm (norm_nonneg _) (by positivity))
      (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp [C];ring)
  exact max_le (bound _ _ hphase.1 hmode.2) (bound _ _ hphase.2 hmode.1)

end RWZ.QNMFirstCorrection
