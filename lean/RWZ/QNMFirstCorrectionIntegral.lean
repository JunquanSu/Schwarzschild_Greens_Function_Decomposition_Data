import RWZ.QNMFirstCorrectionBessel

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def jOneDensity (y : ℝ) : ℝ := (jOne y)^2/sqrt y
noncomputable def jOneIntegral : ℝ := ∫y : ℝ in Ioi 0,jOneDensity y

theorem jOne_density_nonneg (y : ℝ) : 0≤jOneDensity y := by
  exact div_nonneg (sq_nonneg _) (sqrt_nonneg _)

theorem jOne_density_continuous : ContinuousOn jOneDensity (Ioi 0) :=
  (jOne_continuous.pow 2).continuousOn.div Real.continuous_sqrt.continuousOn
    (fun _ hy => (sqrt_pos.mpr hy).ne')

theorem jOne_density_majorant : ∃C : ℝ,0<C ∧ ∀y : ℝ,0<y →
    jOneDensity y≤C*besselMatchMajorant y := by
  obtain ⟨M,hM,hm⟩ := jOne_origin_bound
  obtain ⟨N,hN,hn⟩ := jOne_tail_bound
  refine ⟨M^2+N,by positivity,?_⟩
  intro y hy
  have hsy : 0<sqrt y := sqrt_pos.mpr hy
  by_cases hsmall : y≤1
  · have hj := hm y ⟨hy.le,hsmall⟩
    have hsq : (jOne y)^2≤M^2 := by nlinarith [sq_abs (jOne y),abs_nonneg (jOne y)]
    simp only [jOneDensity,besselMatchMajorant,if_pos hsmall]
    calc
      _≤M^2/sqrt y := div_le_div_of_nonneg_right hsq hsy.le
      _≤(M^2+N)*(1/sqrt y) := by rw [mul_one_div];gcongr;linarith
  · have hy1 : 1≤y := (lt_of_not_ge hsmall).le
    have hj := hn y hy1
    have hsq : (jOne y)^2≤N/y := (le_div_iff₀ hy).mpr (by nlinarith only [hj])
    simp only [jOneDensity,besselMatchMajorant,if_neg hsmall]
    calc
      _≤(N/y)/sqrt y := div_le_div_of_nonneg_right hsq hsy.le
      _=N*(1/(y*sqrt y)) := by field_simp
      _≤(M^2+N)*(1/(y*sqrt y)) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem jOne_density_integrable : IntegrableOn jOneDensity (Ioi 0) := by
  obtain ⟨C,hC,hb⟩ := jOne_density_majorant
  apply (bessel_match_majorant_integrable.const_mul C).mono'
    (jOne_density_continuous.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (jOne_density_nonneg y)]
  exact hb y hy

theorem jOne_positive_somewhere : ∃y : ℝ,0<y ∧ 0<jOne y := by
  have ht := hasDerivAt_iff_tendsto_slope.mp jOne_derivative_zero
  have hp : ∀ᶠy : ℝ in 𝓝[≠] 0,(1/4:ℝ)<slope jOne 0 y :=
    ht.eventually (eventually_gt_nhds (by norm_num : (1/4:ℝ)<1/2))
  obtain ⟨δ,hδ,hregion⟩ := Metric.mem_nhdsWithin_iff.mp hp
  have hy : 0<δ/2 := half_pos hδ
  have hb : δ/2∈ball (0:ℝ) δ := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hy]
    linarith
  have he := hregion ⟨hb,hy.ne'⟩
  change (1/4:ℝ)<slope jOne 0 (δ/2) at he
  rw [slope_def_field,jOne_zero,sub_zero,sub_zero] at he
  refine ⟨δ/2,hy,?_⟩
  have hd : 0<jOne (δ/2)/(δ/2) := by linarith
  rcases div_pos_iff.mp hd with hh|hh
  · exact hh.1
  · exact False.elim ((not_lt_of_ge hy.le) hh.2)

/-- Actual convergent Bessel product integral, with no Gamma-value premise. -/
theorem jOne_integral_positive : 0<jOneIntegral := by
  obtain ⟨y,hy,hj⟩ := jOne_positive_somewhere
  let U : Set ℝ := Ioi 0∩jOneDensity ⁻¹' Ioi 0
  have hopen : IsOpen U := jOne_density_continuous.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hpos : 0<jOneDensity y := div_pos (sq_pos_of_pos hj) (sqrt_pos.mpr hy)
  have hmeasure : 0<volume U := hopen.measure_pos volume ⟨y,hy,hpos⟩
  unfold jOneIntegral
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun y=>jOne_density_nonneg y)) jOne_density_integrable).mpr
  apply hmeasure.trans_le
  apply measure_mono
  intro x hx
  exact ⟨ne_of_gt hx.2,hx.1⟩

end RWZ.QNMFirstCorrection
