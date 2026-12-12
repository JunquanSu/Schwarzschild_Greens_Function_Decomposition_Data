import RWZ.BesselPerturbationIterates

/-! Sharp cumulative-mass bound for the actual regular Green action.
This retains H(s)->0 for the unit regular endpoint, rather than replacing
H by4 before the endpoint argument. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology

theorem bessel_perturbation_operator_integrable_norm (first upper : Bool) {q f : ℝ → ℂ} {ε Y s : ℝ}
    (hq : BesselPerturbationData q ε) (hY : 0 ≤ Y) (hfc : ContinuousOn f (Ioi 0))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ Y * besselMatchWeight false t) (hs : 0 < s) :
    IntegrableOn (fun t => besselMatchPathRow first upper s t * (q t * f t)) (Ioc 0 s) ∧
      (∫ t : ℝ in Ioc 0 s, ‖besselMatchPathRow first upper s t * (q t * f t)‖) ≤
        (ε * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s) * besselPerturbationMass s := by
  let K := ε * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s
  have hI := (bessel_match_actual_action_integrable_bound first upper hs hq.nonneg hY q f
    ((hq.continuous.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc)
    ((hfc.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => hq.bound t ht.1) (fun t ht => hf t ht.1)).1
  have hi : IntegrableOn (fun t => besselMatchPathRow first upper s t * (q t * f t)) (Ioc 0 s) :=
    hI.congr_fun (fun _ _ => by ring) measurableSet_Ioc
  refine ⟨hi, ?_⟩
  have hd : IntegrableOn (fun t => K * besselMatchMajorant t) (Ioc 0 s) :=
    (bessel_match_majorant_integrable.mono_set (fun _ ht => ht.1)).const_mul K
  calc
    _ ≤ ∫ t : ℝ in Ioc 0 s, K * besselMatchMajorant t := by
      apply integral_mono_ae hi.norm hd
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, bessel_match_path_row_norm, norm_mul]
      have hh := bessel_match_actual_perturbation_integrand first upper ht.1 ht.2 hq.nonneg hY
        (hq.bound t ht.1) (hf t ht.1)
      simpa only [K, norm_mul, mul_assoc] using hh
    _ = K * besselPerturbationMass s := by
      rw [MeasureTheory.integral_const_mul, bessel_perturbation_mass_eq_integral hs.le]

theorem bessel_perturbation_operator_mass_bound (first upper : Bool) {q f : ℝ → ℂ} {ε Y s : ℝ}
    (hq : BesselPerturbationData q ε) (hY : 0 ≤ Y) (hfc : ContinuousOn f (Ioi 0))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ Y * besselMatchWeight false t) (hs : 0 < s) :
    ‖besselPerturbationGreenRow first upper (fun t => q t * f t) s‖ ≤
      (ε * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s) * besselPerturbationMass s :=
  (norm_integral_le_integral_norm _).trans
    (bessel_perturbation_operator_integrable_norm first upper hq hY hfc hf hs).2

end RWZ
