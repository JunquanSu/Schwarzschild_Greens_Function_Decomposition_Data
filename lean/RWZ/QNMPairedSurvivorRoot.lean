import RWZ.QNMPairedSurvivorAlgebra

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- Taylor control uses the actual selected root shift and its proven
quadratic remainder. This is not differentiation of a pointwise estimate. -/
theorem actual_root_exponential_first (ell : ℕ) (hell : 2≤ell) (q : ℂ) :
    FirstExpansion (fun n=>Complex.exp (q*(sPole ell hell n-PhysicalQNM.center n))) (q*shift ell) := by
  obtain ⟨Nf,Cf,hCf,hf⟩ := actual_root_first ell hell
  obtain ⟨Nr,Cr,hCr,hr⟩ := actual_physical_qnm_zeros ell hell
  let D := ‖q‖*Cr/(2*Real.pi)
  have hD : 0≤D := by dsimp [D];positivity
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 D
  refine ⟨max Nf (max Nr Nc),D^2+‖q‖*Cf+1,by positivity,?_⟩
  intro n hn
  have hnf : Nf≤n := (le_max_left _ _).trans hn
  have hnr : Nr≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc : Nc≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hR := realCenter_pos n
  let z := q*(sPole ell hell n-PhysicalQNM.center n)
  have hz : ‖z‖≤D/Real.sqrt (realCenter n) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hr n hnr).displacement (norm_nonneg q)).trans_eq (by dsimp [D];ring)
  have hz1 : ‖z‖≤1 := (hz.trans (hcut n hnc).2.2.2).trans (by norm_num)
  have hz2 : ‖z‖^2≤D^2/realCenter n := by
    calc
      _ ≤ (D/Real.sqrt (realCenter n))^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ = _ := by rw [div_pow,Real.sq_sqrt hR.le]
  have hid : Complex.exp z-(1+(q*shift ell)*eps n)=
      (Complex.exp z-1-z)+q*((sPole ell hell n-PhysicalQNM.center n)-shift ell*eps n) := by dsimp [z];ring
  rw [hid]
  calc
    _ ≤ ‖Complex.exp z-1-z‖+‖q‖*‖(sPole ell hell n-PhysicalQNM.center n)-shift ell*eps n‖ := by
      simpa only [norm_mul] using norm_add_le (Complex.exp z-1-z) (q*((sPole ell hell n-PhysicalQNM.center n)-shift ell*eps n))
    _ ≤ D^2/realCenter n+‖q‖*(Cf/realCenter n) :=
      add_le_add ((Complex.norm_exp_sub_one_sub_id_le hz1).trans hz2)
        (mul_le_mul_of_nonneg_left (hf n hnf) (norm_nonneg _))
    _ ≤ _ := by rw [←mul_div_assoc,←add_div];exact div_le_div_of_nonneg_right (by linarith) hR.le

/-- The factor -R/s has no half-order correction. The actual root disk,
not an assumed root location, supplies the automatic denominator bound. -/
theorem actual_inverse_frequency_first (ell : ℕ) (hell : 2≤ell) :
    FirstExpansion (fun n=>-(realCenter n:ℂ)/sPole ell hell n) 0 := by
  obtain ⟨Nr,Cr,hCr,hr⟩ := actual_physical_qnm_zeros ell hell
  let a := height+2
  have ha : 0<a := width_pos
  obtain ⟨Nc,hcut⟩ := index_cutoff ell (2*a) 1
  refine ⟨max Nr Nc,2*a,by positivity,?_⟩
  intro n hn
  have hf := hr n ((le_max_left _ _).trans hn)
  have hbig := (hcut n ((le_max_right _ _).trans hn)).1
  have hR := realCenter_pos n
  have haR : ‖sPole ell hell n+(realCenter n:ℂ)‖≤a := by
    exact le_of_lt (by simpa only [mem_ball,dist_eq_norm,sub_neg_eq_add] using center_disk_interior n hf.mem_disk)
  have hl : realCenter n/2≤‖sPole ell hell n‖ := by
    have h := norm_sub_le (sPole ell hell n+(realCenter n:ℂ)) (sPole ell hell n)
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at h
    linarith
  have hs : 0<‖sPole ell hell n‖ := lt_of_lt_of_le (half_pos hR) hl
  have he : -(realCenter n:ℂ)/sPole ell hell n-(1+0*eps n)=
      -(sPole ell hell n+(realCenter n:ℂ))/sPole ell hell n := by
    field_simp [norm_pos_iff.mp hs];ring
  rw [he,norm_div,norm_neg]
  calc
    _ ≤ a/(realCenter n/2) := div_le_div₀ (by positivity) haR (half_pos hR) hl
    _ = _ := by ring

end RWZ.QNMPairedSurvivor
