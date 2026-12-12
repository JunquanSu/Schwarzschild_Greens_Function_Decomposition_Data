import RWZ.QNMFirstCorrectionRayIntegral

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem tail_weight_integrable {T : ℝ} (hT : 0<T) :
    IntegrableOn (fun y : ℝ=>1/(y*sqrt y)) (Ioi T) := by
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hT).congr_fun _ measurableSet_Ioi
  intro y hy
  exact (bessel_match_large_weight_rpow (hT.trans hy)).symm

theorem tail_weight_integral {T : ℝ} (hT : 0<T) :
    (∫y : ℝ in Ioi T,1/(y*sqrt y))=2/sqrt T := by
  have he : (∫y : ℝ in Ioi T,1/(y*sqrt y))=∫y : ℝ in Ioi T,y^(-3/2:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy=>bessel_match_large_weight_rpow (hT.trans hy))
  rw [he,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hT]
  norm_num
  rw [show -(1/2:ℝ)=(-1/2:ℝ) by ring]
  rw [←bessel_match_small_weight_rpow hT]
  ring

theorem jOne_tail_integral_bound : ∃M : ℝ,0<M ∧ ∀T : ℝ,1≤T →
    (∫y : ℝ in Ioi T,jOneDensity y)≤2*M/sqrt T := by
  obtain ⟨M,hM,hm⟩ := jOne_tail_bound
  refine ⟨M,hM,?_⟩
  intro T hT
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hj : IntegrableOn jOneDensity (Ioi T) :=
    jOne_density_integrable.mono_set (fun y hy=>hTp.trans hy)
  calc
    _≤∫y : ℝ in Ioi T,M*(1/(y*sqrt y)) := by
      apply setIntegral_mono_on hj ((tail_weight_integrable hTp).const_mul M) measurableSet_Ioi
      intro y hy
      have hp : 0<y := hTp.trans hy
      have hb := hm y (hT.trans hy.le)
      unfold jOneDensity
      apply (div_le_iff₀ (sqrt_pos.mpr hp)).mpr
      have hh : (jOne y)^2≤M/y := (le_div_iff₀ hp).mpr (by nlinarith only [hb])
      exact hh.trans_eq (by field_simp;ring)
    _=M*(2/sqrt T) := by rw [MeasureTheory.integral_const_mul,tail_weight_integral hTp]
    _=2*M/sqrt T := by ring

noncomputable def truncatedJ (T : ℝ) : ℝ := ∫y in (0:ℝ)..T,jOneDensity y

theorem jOne_finite_interval {T : ℝ} (hT : 0≤T) : IntervalIntegrable jOneDensity volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact jOne_density_integrable.mono_set (fun y hy=>hy.1)

theorem jOne_truncation_identity {T : ℝ} (hT : 0≤T) :
    jOneIntegral-truncatedJ T=∫y : ℝ in Ioi T,jOneDensity y := by
  have hj : IntegrableOn jOneDensity (Ioc (0:ℝ) T) volume :=
    jOne_density_integrable.mono_set (fun y hy=>hy.1)
  have hi : IntegrableOn jOneDensity (Ioi T) :=
    jOne_density_integrable.mono_set (fun y hy=>lt_of_le_of_lt hT hy)
  have hpartition : Ioc (0:ℝ) T ∪ Ioi T=Ioi 0 := by
    ext y
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨ha,hb⟩|hc)
      · exact ha
      · exact lt_of_le_of_lt hT hc
    · intro hy
      rcases le_or_gt y T with ht|ht
      · exact Or.inl ⟨hy,ht⟩
      · exact Or.inr ht
  have he : (∫y : ℝ in Ioc (0:ℝ) T ∪ Ioi T,jOneDensity y)=
      (∫y : ℝ in Ioc (0:ℝ) T,jOneDensity y)+(∫y : ℝ in Ioi T,jOneDensity y) := setIntegral_union (f:=jOneDensity)
    (show Disjoint (Ioc (0:ℝ) T) (Ioi T) from disjoint_left.mpr (fun y hy ht=>not_lt_of_ge hy.2 ht))
    measurableSet_Ioi hj hi
  rw [hpartition,←intervalIntegral.integral_of_le hT] at he
  unfold jOneIntegral truncatedJ
  linear_combination he

end RWZ.QNMFirstCorrection
