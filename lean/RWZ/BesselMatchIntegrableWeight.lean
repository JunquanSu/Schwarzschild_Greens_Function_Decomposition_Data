import RWZ.BesselMatchWeights

/-! Exact L1 majorant with separately justified origin and infinity pieces.
No conditionally convergent Fourier integral is used. -/
namespace RWZ
open Set MeasureTheory intervalIntegral
open scoped Topology Real

theorem bessel_match_small_weight_rpow {t : ℝ} (ht : 0 < t) :
    1 / Real.sqrt t = t ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow, one_div]

theorem bessel_match_large_weight_rpow {t : ℝ} (ht : 0 < t) :
    1 / (t * Real.sqrt t) = t ^ (-3 / 2 : ℝ) := by
  rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by ring, Real.rpow_neg ht.le,
    Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

theorem bessel_match_majorant_small_integrable :
    IntegrableOn besselMatchMajorant (Ioc (0 : ℝ) 1) := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  apply h.congr_fun _ measurableSet_Ioc
  intro t ht
  simp only [besselMatchMajorant, if_pos ht.2]
  exact (bessel_match_small_weight_rpow ht.1).symm

theorem bessel_match_majorant_large_integrable :
    IntegrableOn besselMatchMajorant (Ioi (1 : ℝ)) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  apply h.congr_fun _ measurableSet_Ioi
  intro t ht
  have ht' : 1 < t := ht
  simp only [besselMatchMajorant, if_neg (not_le.mpr ht')]
  exact (bessel_match_large_weight_rpow (by linarith only [ht'])).symm

theorem bessel_match_majorant_small_integral :
    (∫ t : ℝ in Ioc 0 1, besselMatchMajorant t) = 2 := by
  have hfun : (∫ t : ℝ in Ioc 0 1, besselMatchMajorant t) =
      ∫ t : ℝ in Ioc 0 1, t ^ (-1 / 2 : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [besselMatchMajorant, if_pos ht.2]
    exact bessel_match_small_weight_rpow ht.1
  rw [hfun, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  norm_num

theorem bessel_match_majorant_large_integral :
    (∫ t : ℝ in Ioi 1, besselMatchMajorant t) = 2 := by
  have hfun : (∫ t : ℝ in Ioi 1, besselMatchMajorant t) =
      ∫ t : ℝ in Ioi 1, t ^ (-3 / 2 : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 1 < t := ht
    simp only [besselMatchMajorant, if_neg (not_le.mpr ht')]
    exact bessel_match_large_weight_rpow (by linarith only [ht'])
  rw [hfun, integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
  norm_num

theorem bessel_match_weight_partition : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
  ext t
  simp only [mem_union, mem_Ioc, mem_Ioi]
  constructor
  · rintro (h | h) <;> linarith
  · intro ht
    rcases le_or_gt t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h

/-- Actual global L1 majorant for both endpoint regimes. -/
theorem bessel_match_majorant_integrable : IntegrableOn besselMatchMajorant (Ioi (0 : ℝ)) := by
  rw [← bessel_match_weight_partition]
  exact bessel_match_majorant_small_integrable.union bessel_match_majorant_large_integrable

theorem bessel_match_majorant_integral :
    (∫ t : ℝ in Ioi 0, besselMatchMajorant t) = 4 := by
  rw [← bessel_match_weight_partition, setIntegral_union (by
    exact disjoint_left.mpr (by intro t ht hl; exact (not_lt_of_ge ht.2) hl))
    measurableSet_Ioi bessel_match_majorant_small_integrable bessel_match_majorant_large_integrable,
    bessel_match_majorant_small_integral, bessel_match_majorant_large_integral]
  norm_num

end RWZ
