import RWZ.SphericalVolterraPrimitiveJet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace RWZ.SphericalVolterraPrimitive
open Complex Set Filter Metric MeasureTheory
open scoped Topology Interval

noncomputable def inverseFreeSquare (ell : ℕ) (w : ℂ) : ℂ := w^(2*ell)/(m ell w)^2
noncomputable def freeMode (ell : ℕ) (w : ℂ) : ℂ := m ell w/w^ell
noncomputable def segmentIntegral (ell : ℕ) (w : ℂ) : ℂ :=
  ∫t in (0:ℝ)..1,w*inverseFreeSquare ell ((t:ℂ)*w)

theorem quotient_primitive_derivative (ell : ℕ) {w : ℂ} (hw : m ell w≠0) :
    HasDerivAt (fun z => quotient ell z/C ell) (inverseFreeSquare ell w) w := by
  have hd := (((n_hasDerivAt ell w).div (m_hasDerivAt ell w) hw).sub_const 1).div_const (C ell)
  convert hd using 1
  dsimp [inverseFreeSquare]
  rw [mul_comm (nFirst ell w),normalized_wronskian]
  field_simp [constant_nonzero ell]
  ring

/-- The inverse square really is f^-2 off the singular origin. -/
theorem inverse_free_square_eq (ell : ℕ) (w : ℂ) :
    inverseFreeSquare ell w=(freeMode ell w)^(-2:ℤ) := by
  dsimp [inverseFreeSquare,freeMode]
  rw [zpow_neg,show (m ell w/w^ell)^(2:ℤ)=(m ell w/w^ell)^2 from zpow_ofNat _ 2,
    div_pow,inv_div,←pow_mul]
  rw [Nat.mul_comm ell 2]

/-- Actual local straight-segment integral, with a radius derived from P(0)≠0.
No global zero-free P assertion is required by the closed kernel. -/
theorem local_segment_primitive (ell : ℕ) :
    ∃ r : ℝ, 0<r ∧ ∀ w : ℂ, ‖w‖<r →
      (∀ t : ℝ, t∈Icc 0 1 → m ell ((t:ℂ)*w)≠0) ∧
      segmentIntegral ell w=quotient ell w/C ell := by
  have hm := (m_analytic ell 0).continuousAt.eventually_ne (m_zero_nonzero ell)
  obtain ⟨r,hr,hmr⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨r,hr,?_⟩
  intro w hw
  have hn (t : ℝ) (ht : t∈Icc 0 1) : m ell ((t:ℂ)*w)≠0 := by
    apply hmr
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ht.2) hw
  refine ⟨hn,?_⟩
  have hp : Continuous (fun t : ℝ => (t:ℂ)*w) := Complex.continuous_ofReal.mul continuous_const
  have hc : ContinuousOn (fun t : ℝ => w*inverseFreeSquare ell ((t:ℂ)*w)) (uIcc (0:ℝ) 1) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have hpt : ContinuousAt (fun t : ℝ => (t:ℂ)*w) t := hp.continuousAt
    simp only [inverseFreeSquare,mul_div_assoc]
    have hmt : ContinuousAt (fun u : ℝ => m ell ((u:ℂ)*w)) t :=
      (m_analytic ell ((t:ℂ)*w)).continuousAt.comp (f:=fun u : ℝ => (u:ℂ)*w) hpt
    exact (continuousAt_const.mul ((hpt.pow (2*ell)).div (hmt.pow 2)
      (pow_ne_zero _ (hn t ht)))).continuousWithinAt
  have hd (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => quotient ell ((t:ℂ)*w)/C ell)
        (w*inverseFreeSquare ell ((t:ℂ)*w)) t := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have h := ((quotient_primitive_derivative ell (hn t ht)).comp (t:ℂ)
      ((hasDerivAt_id (t:ℂ)).mul_const w)).comp_ofReal
    convert h using 1
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simpa [segmentIntegral,quotient_zero] using hI

theorem local_volterra_identity (ell : ℕ) :
    ∃ r : ℝ, 0<r ∧ ∀ w : ℂ, ‖w‖<r → w≠0 →
      kernel ell w=(freeMode ell w)^2*segmentIntegral ell w := by
  obtain ⟨r,hr,hi⟩ := local_segment_primitive ell
  refine ⟨r,hr,?_⟩
  intro w hw hw0
  obtain ⟨hn,hI⟩ := hi w hw
  have hm : m ell w≠0 := by simpa using hn 1 (by norm_num)
  rw [hI,kernel_off_zero ell hw0,raw_kernel_mn]
  dsimp [freeMode,quotient]
  field_simp [hw0,hm,constant_nonzero ell]
  ring

end RWZ.SphericalVolterraPrimitive
