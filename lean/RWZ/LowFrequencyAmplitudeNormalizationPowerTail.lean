import RWZ.LowFrequencyAmplitudeNormalizationBounds

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_shifted_rpow_tail {a t : ℝ} (ha : a < -1) (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => (1+u)^a) (Ioi t) ∧
      (∫ u : ℝ in Ioi t,(1+u)^a)= -(1+t)^(a+1)/(a+1) := by
  have hn : a+1 ≠ 0 := ne_of_lt (by linarith)
  have hd (u : ℝ) (hu : u ∈ Ici t) :
      HasDerivAt (fun v : ℝ => (1+v)^(a+1)/(a+1)) ((1+u)^a) u := by
    have hp : 0 < 1+u := by have hut : t ≤ u := hu; linarith
    have hl : HasDerivAt (fun v : ℝ => 1+v) 1 u := by
      simpa using (hasDerivAt_id u).const_add (1:ℝ)
    convert ((Real.hasDerivAt_rpow_const (x:=1+u) (p:=a+1) (Or.inl hp.ne')).comp u hl).div_const (a+1) using 1
    field_simp [hn]
  have hlim : Tendsto (fun u : ℝ => (1+u)^(a+1)/(a+1)) atTop (𝓝 (0/(a+1))) := by
    apply Tendsto.div_const
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -(a+1))).comp
      (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
    simpa only [neg_neg] using h
  have hp (u : ℝ) (hu : u ∈ Ioi t) : 0 ≤ (1+u)^a :=
    Real.rpow_nonneg (by have hut : t < u := hu; linarith) _
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hp hlim
  refine ⟨hi,?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim
  simpa only [zero_div,zero_sub,neg_div] using h

theorem low_frequency_amplitude_inverse_power_tail (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => 1/(1+u)^(n+2)) (Ioi t) ∧
      (∫ u : ℝ in Ioi t,1/(1+u)^(n+2))=1/((n+1:ℝ)*(1+t)^(n+1)) := by
  have ha : -((n:ℝ)+2) < -1 := by
    have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have h := low_frequency_amplitude_shifted_rpow_tail ha ht
  have he (u : ℝ) (hu : u ∈ Ioi t) : (1+u)^(-((n:ℝ)+2))=1/(1+u)^(n+2) := by
    have hp : 0 ≤ 1+u := by have htu : t < u := hu; linarith
    rw [show -((n:ℝ)+2) = -((n+2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg hp,Real.rpow_natCast,one_div]
  refine ⟨h.1.congr_fun he measurableSet_Ioi,?_⟩
  have hint : (∫ u : ℝ in Ioi t,(1+u)^(-((n:ℝ)+2)))=∫ u : ℝ in Ioi t,1/(1+u)^(n+2) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact he u hu
  rw [←hint,h.2,show -((n:ℝ)+2)+1 = -((n+1:ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg (by linarith : 0 ≤ 1+t),Real.rpow_natCast,neg_div_neg_eq]
  simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev,one_mul]

end RWZ
