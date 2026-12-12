import RWZ.SpectralContourCompletionQNMPair

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

/-- Geometry only, also at low default indices; it does not assert that a
default index is a physical pole. The physical wrappers separately require
the automatic high-root theorem. -/
theorem selected_disk_geometry (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    sPole ell hell n∈closedBall (center n) radius := by
  classical
  by_cases h : rootExists ell hell n
  · exact (sPole_spec ell hell n h).1
  · simp only [sPole,dif_neg h]
    exact mem_closedBall_self radius_pos.le

theorem selected_coordinate_bounds (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    |(sPole ell hell n).re+realCenter n|≤radius ∧
      |(sPole ell hell n).im+height|≤radius := by
  have hn : ‖sPole ell hell n-center n‖≤radius := by
    simpa only [mem_closedBall,dist_eq_norm] using selected_disk_geometry ell hell n
  constructor
  · simpa only [Complex.sub_re,PhysicalQNM.center,neg_re,Complex.ofReal_re,mul_re,I_re,I_im,
      Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,neg_zero,sub_neg_eq_add]
      using (Complex.abs_re_le_norm (sPole ell hell n-center n)).trans hn
  · simpa only [Complex.sub_im,PhysicalQNM.center,neg_im,Complex.ofReal_im,mul_im,I_re,I_im,
      Complex.ofReal_re,zero_mul,one_mul,mul_zero,zero_add,zero_sub,neg_zero,sub_neg_eq_add]
      using (Complex.abs_im_le_norm (sPole ell hell n-center n)).trans hn

theorem selected_frequency_coordinates (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    0<(kPole ell hell n).re ∧ (kPole ell hell n).re<height+1 ∧
      (kPole ell hell n).im<0 ∧
      |(kPole ell hell n).im+realCenter n|≤radius := by
  have hb := selected_coordinate_bounds ell hell n
  have hbank := center_disk_plus_bank n _ (selected_disk_geometry ell hell n)
  have he : (kPole ell hell n).re= -(sPole ell hell n).im ∧
      (kPole ell hell n).im=(sPole ell hell n).re := by simp [kPole]
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  refine ⟨hbank.2.1,?_,?_,?_⟩
  · rw [he.1]
    linarith [(abs_le.mp hb.2).1,radius_clearance]
  · rw [he.2]
    have hh := (abs_le.mp hb.1).2
    unfold realCenter at hh
    linarith [radius_clearance]
  · simpa only [he.2] using hb.1

/-- The shifted radius R_m=m/2+1/8 contains precisely the selected indices
n<m, because their centers are n/2+1/4. This is an exact integer cutoff,
not a fitted enumeration. -/
theorem selected_good_box_iff (ell : ℕ) (hell : 2≤ell) (m n : ℕ) {c : ℝ}
    (hc : 0<c) (hR : height+1≤goodRadius m) :
    kPole ell hell n∈outerBox (goodRadius m) c ↔ n<m := by
  have hb := selected_frequency_coordinates ell hell n
  have him := abs_le.mp hb.2.2.2
  have hreal : (kPole ell hell n).re∈Icc (-goodRadius m) (goodRadius m) :=
    ⟨by linarith [good_radius_positive m],hb.2.1.le.trans hR⟩
  change (kPole ell hell n).re∈Icc (-goodRadius m) (goodRadius m) ∧
    (kPole ell hell n).im∈Icc (-goodRadius m) c ↔ n<m
  constructor
  · intro hk
    by_contra hn
    have hnm : (m:ℝ)≤(n:ℝ) := by exact_mod_cast le_of_not_gt hn
    have ha := hk.2.1
    unfold realCenter at him
    unfold goodRadius at ha
    linarith [radius_clearance]
  · intro hn
    have hnm : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m from hn)
    refine ⟨hreal,?_,hb.2.2.1.le.trans hc.le⟩
    unfold realCenter at him
    unfold goodRadius
    linarith [radius_clearance]

theorem selected_conjugate_frequency (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    (I*conj (sPole ell hell n)).re= -(kPole ell hell n).re ∧
      (I*conj (sPole ell hell n)).im=(kPole ell hell n).im := by
  simp [kPole]

theorem selected_conjugate_good_box_iff (ell : ℕ) (hell : 2≤ell) (m n : ℕ) {c : ℝ}
    (hc : 0<c) (hR : height+1≤goodRadius m) :
    I*conj (sPole ell hell n)∈outerBox (goodRadius m) c ↔ n<m := by
  rw [←selected_good_box_iff ell hell m n hc hR]
  have he := selected_conjugate_frequency ell hell n
  change (-goodRadius m≤(I*conj (sPole ell hell n)).re ∧
      (I*conj (sPole ell hell n)).re≤goodRadius m) ∧
      (-goodRadius m≤(I*conj (sPole ell hell n)).im ∧ (I*conj (sPole ell hell n)).im≤c) ↔ _
  rw [he.1,he.2]
  change _ ↔ (-goodRadius m≤(kPole ell hell n).re ∧ (kPole ell hell n).re≤goodRadius m) ∧ _
  constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h3⟩

theorem selected_outside_small_origin (ell : ℕ) (hell : 2≤ell) (n : ℕ) {ε : ℝ}
    (hε : ε<1/8) :
    kPole ell hell n∉originBox ε ∧ I*conj (sPole ell hell n)∉originBox ε := by
  have hb := selected_frequency_coordinates ell hell n
  have hi := (abs_le.mp hb.2.2.2).2
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  have he := selected_conjugate_frequency ell hell n
  have haway : ε≤|(kPole ell hell n).im| := by
    rw [abs_of_neg hb.2.2.1]
    unfold realCenter at hi
    linarith [radius_clearance]
  exact ⟨fun hk => (not_lt_of_ge haway) hk.2,
    fun hk => (not_lt_of_ge (by simpa only [he.2] using haway)) hk.2⟩

end RWZ.SpectralContourCompletion
