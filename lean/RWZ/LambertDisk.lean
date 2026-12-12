import RWZ.HorizonODEUniqueness
import Mathlib.Topology.MetricSpace.Contracting

/-! Construct the actual complex physical inverse by a contraction on the
closed unit t-disk. This avoids using a Lambert coefficient formula as an
unproved premise. Analyticity and boundary coefficient bounds are later nodes. -/
namespace RWZ
open Complex Set Metric Filter
open scoped Topology

noncomputable def lambertPhi (z t : ℂ) : ℂ := z*Complex.exp (t-1)

theorem lambert_phi_bound (z t : ℂ) (ht : ‖t‖ ≤ 1) : ‖lambertPhi z t‖ ≤ ‖z‖ := by
  have hre : (t-1).re ≤ 0 := by
    simp only [sub_re,one_re]
    linarith [Complex.re_le_norm t]
  unfold lambertPhi
  rw [norm_mul,Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hre) (norm_nonneg z)).trans_eq (mul_one _)

theorem lambert_phi_derivative (z t : ℂ) :
    HasDerivAt (lambertPhi z) (lambertPhi z t) t := by
  have h := ((Complex.hasDerivAt_exp (t-1)).comp t ((hasDerivAt_id t).sub_const 1)).const_mul z
  simpa only [mul_one] using h

theorem lambert_phi_lipschitz (z u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖lambertPhi z u-lambertPhi z v‖ ≤ ‖z‖*‖u-v‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (lambert_phi_derivative z t).hasDerivWithinAt)
    (fun t ht => lambert_phi_bound z t (by simpa only [mem_closedBall,dist_zero_right] using ht))
    (convex_closedBall (0:ℂ) 1)
  · simpa only [mem_closedBall,dist_zero_right] using hv
  · simpa only [mem_closedBall,dist_zero_right] using hu

abbrev LambertDisk := Metric.closedBall (0:ℂ) 1

noncomputable def lambertDiskMap (z : ℂ) (hz : ‖z‖ ≤ 1) : LambertDisk → LambertDisk :=
  fun t => ⟨lambertPhi z t,by
    simp only [LambertDisk,mem_closedBall,dist_zero_right]
    exact (lambert_phi_bound z t (by simpa only [mem_closedBall,dist_zero_right] using t.property)).trans hz⟩

theorem lambert_disk_contracting (z : ℂ) (hz : ‖z‖ < 1) :
    ContractingWith ‖z‖₊ (lambertDiskMap z hz.le) := by
  refine ⟨hz,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  change dist (lambertPhi z u) (lambertPhi z v) ≤ ‖z‖*dist (u:ℂ) (v:ℂ)
  simp only [dist_eq_norm]
  exact lambert_phi_lipschitz z u v
    (by simpa only [mem_closedBall,dist_zero_right] using u.property)
    (by simpa only [mem_closedBall,dist_zero_right] using v.property)

private instance : Nonempty LambertDisk := ⟨⟨0,by simp⟩⟩
private instance : CompleteSpace LambertDisk := isClosed_closedBall.completeSpace_coe

noncomputable def physicalLambertT (z : ℂ) : ℂ :=
  if hz : ‖z‖ < 1 then
    (ContractingWith.fixedPoint (lambertDiskMap z hz.le) (lambert_disk_contracting z hz):LambertDisk)
  else 0

/-- Existence on the whole open physical disk from the actual contraction,
with its defining inverse equation and a proved disk bound. -/
theorem physical_lambert_fixed (z : ℂ) (hz : ‖z‖ < 1) :
    physicalLambertT z = z*Complex.exp (physicalLambertT z-1) ∧
      ‖physicalLambertT z‖ ≤ ‖z‖ := by
  let tt : LambertDisk := ContractingWith.fixedPoint (lambertDiskMap z hz.le) (lambert_disk_contracting z hz)
  have hf : Function.IsFixedPt (lambertDiskMap z hz.le) tt :=
    ContractingWith.fixedPoint_isFixedPt (lambert_disk_contracting z hz)
  have he : lambertPhi z tt = (tt:ℂ) := congrArg (fun t : LambertDisk => (t:ℂ)) hf
  have ht : ‖(tt:ℂ)‖ ≤ 1 := by
    simpa only [LambertDisk,mem_closedBall,dist_zero_right] using tt.property
  rw [physicalLambertT,dif_pos hz]
  change (tt:ℂ) = z*Complex.exp ((tt:ℂ)-1) ∧ ‖(tt:ℂ)‖ ≤ ‖z‖
  refine ⟨he.symm,?_⟩
  have hb := lambert_phi_bound z tt ht
  rw [he] at hb
  exact hb

theorem physical_lambert_unique (z t : ℂ) (hz : ‖z‖ < 1) (ht : ‖t‖ ≤ 1)
    (he : t = z*Complex.exp (t-1)) : t = physicalLambertT z := by
  let tt : LambertDisk := ⟨t,by simpa only [mem_closedBall,dist_zero_right] using ht⟩
  have hf : Function.IsFixedPt (lambertDiskMap z hz.le) tt := by
    apply Subtype.ext
    exact he.symm
  have h := (lambert_disk_contracting z hz).fixedPoint_unique hf
  have hc := congrArg (fun t : LambertDisk => (t:ℂ)) h
  simpa only [physicalLambertT,dif_pos hz] using hc

theorem physical_lambert_zero : physicalLambertT 0 = 0 := by
  have h := (physical_lambert_fixed 0 (by norm_num)).1
  simpa using h

noncomputable def physicalComplexRho (z : ℂ) : ℂ := 1-physicalLambertT z

/-- The actual source inverse equation on the physical open disk. -/
theorem physical_complex_rho_inverse (z : ℂ) (hz : ‖z‖ < 1) :
    (1-physicalComplexRho z)*Complex.exp (physicalComplexRho z) = z := by
  have hf := (physical_lambert_fixed z hz).1
  unfold physicalComplexRho
  rw [sub_sub_cancel]
  calc
    _ = (z*Complex.exp (physicalLambertT z-1))*Complex.exp (1-physicalLambertT z) := by
      nth_rw 1 [hf]
    _ = z := by rw [mul_assoc,←Complex.exp_add]; simp

theorem physical_complex_rho_re_positive (z : ℂ) (hz : ‖z‖ < 1) :
    0 < (physicalComplexRho z).re := by
  have hb := (physical_lambert_fixed z hz).2
  unfold physicalComplexRho
  simp only [sub_re,one_re]
  linarith [Complex.re_le_norm (physicalLambertT z)]

/-- The extra Zerilli rational pole is excluded on the constructed physical
open disk, using a proved inverse and real-part bound. -/
theorem physical_zerilli_lambert_pole_excluded {lam : ℝ} (hlam : 0 < lam) (z : ℂ) (hz : ‖z‖ < 1) :
    (lam:ℂ)*physicalComplexRho z+3/2 ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hp := physical_complex_rho_re_positive z hz
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,zero_re] at hr
  norm_num at hr
  nlinarith [mul_pos hlam hp]
end RWZ
