import RWZ.QNMFirstCorrectionActual
import Mathlib.Data.Real.Pi.Bounds

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory ExteriorMatchingEndpoint
open scoped Topology

noncomputable def farHeight : ℝ := max ExteriorCollar.farHeight (π+2)+1

theorem far_height_admissible : ExteriorCollar.farHeight<farHeight ∧ π+2<farHeight := by
  unfold farHeight
  constructor <;> linarith [le_max_left ExteriorCollar.farHeight (π+2),le_max_right ExteriorCollar.farHeight (π+2)]

theorem long_transfer_time {R δ t : ℝ} (hR : 0<R) (_hδ : 0≤δ) (hδ1 : δ≤1)
    (ht : t∈window δ R) :
    0≤transferTime R farHeight t ∧ transferTime R farHeight t≤farHeight := by
  have htAbs : |t|≤δ*R := abs_le.mpr (by simpa only [window,mem_Icc,neg_mul] using ht)
  have hratio : |t/R|≤δ := by
    rw [abs_div,abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr htAbs
  have hb := far_height_admissible.2
  have hp := Real.pi_gt_three
  unfold transferTime
  have hrat := abs_le.mp hratio
  constructor <;> linarith

/-- Uniform actual family bound on the entire long physical path. -/
theorem transfer_state_uniform (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃M : ℝ,0<M ∧ ∀(R δ t : ℝ) (s : ℂ),8*(a+1)≤R →
      ‖s+(R:ℂ)‖≤a → 0≤δ → δ≤1 → t∈window δ R →
      ‖transferState ell a R farHeight s t‖≤M := by
  obtain ⟨M,hM,hm⟩ := descent_subinterval_state_bound ell hell ha far_height_admissible.1
  refine ⟨Real.exp (π*a)*M,by positivity,?_⟩
  intro R δ t s hR hs hδ hδ1 ht
  have hRp := (ExteriorCollar.collar_tilt_control ha hR).1
  have htime := long_transfer_time hRp hδ hδ1 ht
  have hstate := hm R s (transferTime R farHeight t) hR hs htime.1 htime.2
  have him : |s.im|≤a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hphase : ‖Complex.exp (s*(I*(π:ℂ)))‖≤Real.exp (π*a) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.mul_im,I_re,I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,mul_zero,sub_zero,zero_sub]
    nlinarith [abs_le.mp him,Real.pi_pos]
  have hidentity : transferState ell a R farHeight s t=
      Complex.exp (s*(I*(π:ℂ))) •
        ((actualState ell a R farHeight s (transferTime R farHeight t)).1,
         -(actualState ell a R farHeight s (transferTime R farHeight t)).2) := by
    unfold transferState
    apply Prod.ext <;> simp [smul_eq_mul,neg_mul,mul_neg]
  rw [hidentity,_root_.norm_smul]
  have hnorm : ‖((actualState ell a R farHeight s (transferTime R farHeight t)).1,
       -(actualState ell a R farHeight s (transferTime R farHeight t)).2)‖≤M := by
    simpa only [actualState,Prod.norm_def,norm_neg] using hstate
  exact mul_le_mul hphase hnorm (norm_nonneg _) (Real.exp_pos _).le

theorem geometry_cutoff_eight {a R : ℝ} (ha : 0≤a)
    (hR : besselAffineFrameDiskCutoff a≤R) : 8*(a+1)≤R := by
  have hh := bessel_affine_frame_cutoff_scalar ha hR
  have hp : 0<R := zero_lt_one.trans_le hh.1
  have hs : sqrt R≤R := by nlinarith [sq_sqrt hp.le,sqrt_nonneg R]
  exact hh.2.1.trans hs

theorem physical_state_analytic (ell : ℕ) (hell : 2≤ell) {a R : ℝ}
    (ha : 0<a) (hR : 8*(a+1)≤R) (t : ℝ) :
    AnalyticOnNhd ℂ (fun s=>transferState ell a R farHeight s t)
      (closedBall (-(R:ℂ)) a) :=
  transfer_state_analytic ell hell ha hR far_height_admissible.1 t

theorem physical_state_bank_dictionary (ell : ℕ) (hell : 2≤ell)
    {a R δ t : ℝ} {s : ℂ} (ha : 0<a) (hR : 8*(a+1)≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (ht : t∈window δ R)
    (hd : 0≤(ExteriorJost.damping s 1).re) :
    transferState ell a R farHeight s t=
      (Complex.exp (s*(I*(π:ℂ)))*ExteriorJost.spatialJost .axial ell 1 s (fixedCollarPoint R t),
       Complex.exp (s*(I*(π:ℂ)))*deriv (ExteriorJost.spatialJost .axial ell 1 s) (fixedCollarPoint R t)/s) := by
  have hRp := (ExteriorCollar.collar_tilt_control ha hR).1
  exact transfer_state_physical_bank ell hell ha hR far_height_admissible.1 hs hd
    (long_transfer_time hRp hδ hδ1 ht).1

/-- GENUINE actual selected UP first variation, absolute O(1/R), on a
whole fixed frequency disk. All q and seed bounds are discharged internally.
The first integral still awaits its explicit Stokes/J1 evaluation. -/
theorem physical_UP_first_variation (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →
      ∀s : ℂ,‖s+(R:ℂ)‖≤a → ∀t∈window δ R,
      ‖actualCoordinates ell a R farHeight s t-actualInitialCoordinates ell a R farHeight δ s-
        firstActualIntegral ell s R δ t (actualInitialCoordinates ell a R farHeight δ s)‖≤C/R := by
  obtain ⟨δ,Rq,Cq,hδ,hδ1,hδa,hRq,hCq,hq⟩ := actual_ordered_first_variation ell hell ha.le
  obtain ⟨M,hM,hm⟩ := transfer_state_uniform ell hell ha
  let Cv := besselAffineFrameBound*M
  have hF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
  have hCv : 0<Cv := mul_pos hF hM
  refine ⟨δ,max Rq (besselAffineFrameDiskCutoff a),Cq*Cv,hδ,hδ1,
    hRq.trans_le (le_max_left _ _),mul_pos hCq hCv,?_⟩
  intro R hR s hs t ht
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans hR
  have hRp : 0<R := hRq.trans_le hRqR
  have h8 := geometry_cutoff_eight ha.le hRg
  let v := actualInitialCoordinates ell a R farHeight δ s
  have hstart : -δ*R∈window δ R := ⟨le_refl _,by nlinarith only [hδ,hRp]⟩
  have hstrip := long_path_strip ha.le hRg hs hδ.le hδa (-δ*R) hstart
  change BesselAffineFrameStrip (besselAffineFramePoint (s/(R:ℂ)) (affineBesselSpeed s R) (-δ*R)) at hstrip
  rw [affine_frame_point_dictionary] at hstrip
  have hv : ‖v‖≤Cv := by
    exact ((besselFramePerturbationInverse (affineBesselPoint s R (-δ*R))).le_opNorm _).trans
      (mul_le_mul (bessel_affine_frame_operator_bounds hstrip).2
        (hm R δ (-δ*R) s h8 hs hδ.le hδ1 hstart) (norm_nonneg _) hF.le)
  have hop := hq R hRqR s hs t ht
  have he := ((longCoordinates s R δ (criticalCollarCoefficient ell s R) t-
    ContinuousLinearMap.id ℂ BesselFramePerturbationState-firstActualIntegral ell s R δ t).le_opNorm v).trans
    (mul_le_mul hop hv (norm_nonneg _) (div_nonneg hCq.le hRp.le))
  rw [actual_coordinates_constructor ell hell ha.le hRg hs hδ.le hδa ht]
  have hh : (Cq/R)*Cv=(Cq*Cv)/R := by ring
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,v,hh] using he

end RWZ.QNMFirstCorrection
