import RWZ.LowFrequencyAmplitudeImaginary
import RWZ.LowFrequencyAmplitudeSheet
import RWZ.LowFrequencyAmplitudeCoulomb

namespace RWZ
open Set Filter Polynomial
open scoped Topology

theorem low_frequency_amplitude_sheet_scaled_real_equation {ν : ℝ} (hν : 0 < ν)
    (Z : ℂ) (hZ : Z ∈ exteriorAnalyticDomain) :
    (-(ν:ℂ)*exteriorAnalyticRho Z).re = -ν*Z.re+
      ν*Real.log ‖-(ν:ℂ)*exteriorAnalyticRho Z+(ν:ℂ)‖-ν*Real.log ν := by
  let r := exteriorAnalyticRho Z
  have hi := exterior_analytic_inverse Z hZ
  have hr1 : r-1 ≠ 0 := Complex.slitPlane_ne_zero hi.1
  have he := congrArg Complex.re hi.2
  simp only [exteriorComplexTortoise,Complex.add_re,Complex.log_re] at he
  change r.re+Real.log ‖r-1‖=Z.re at he
  have hn : ‖-(ν:ℂ)*r+(ν:ℂ)‖=ν*‖r-1‖ := by
    calc
      _ = ‖-(ν:ℂ)*(r-1)‖ := by congr 1; ring
      _ = _ := by simp [norm_mul,Real.norm_eq_abs,abs_of_pos hν]
  rw [hn,Real.log_mul hν.ne' (norm_ne_zero_iff.mpr hr1)]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,sub_zero]
  linear_combination -ν*he

/-- ACTUAL sheet root avoidance on an entire vertical line, uniformly
for all its points, as nu->0+. The coefficient polynomial is the exact
spherical reference; its imaginary-axis nonvanishing is proved, not assumed.
This removes reference poles on the actual NIA comparison rays. A uniform
comparison bound and the actual lateral UP limit remain separate obligations. -/
theorem low_frequency_amplitude_lateral_sheet_reference_nonzero (ell : ℕ) (A : ℝ) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ Z : ℂ, Z ∈ exteriorAnalyticDomain → Z.re=A →
      (lowFrequencyAmplitudeComplexPolynomial ell).eval (-(ν:ℂ)*exteriorAnalyticRho Z) ≠ 0 := by
  classical
  let P := lowFrequencyAmplitudeComplexPolynomial ell
  have hc : lowFrequencyActualUPConstant ell ≠ 0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have hp : P ≠ 0 := by
    intro hz
    have h := low_frequency_amplitude_complex_zero ell
    change P.eval 0=lowFrequencyActualUPConstant ell at h
    rw [hz,eval_zero] at h
    exact hc h.symm
  have ht : Tendsto (fun ν : ℝ => ν) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun ν : ℝ => ν*Real.log ν) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have havoid : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ z ∈ P.roots.toFinset,
      -ν*A+ν*Real.log ‖z+(ν:ℂ)‖-ν*Real.log ν ≠ z.re := by
    rw [eventually_all_finset]
    intro z hz
    have hroot : P.eval z=0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
    have hz0 : z ≠ 0 := by
      intro he
      rw [he] at hroot
      exact hc ((low_frequency_amplitude_complex_zero ell).symm.trans hroot)
    have hzr : z.re ≠ 0 := by
      intro he
      have hform : z=(z.im:ℂ)*Complex.I := by
        apply Complex.ext <;> simp [he,Complex.mul_re,Complex.mul_im]
      rw [hform] at hroot
      exact low_frequency_amplitude_imaginary_ne_zero ell z.im hroot
    have hcl : ContinuousAt (fun ν : ℝ => Real.log ‖z+(ν:ℂ)‖) 0 := by
      apply ContinuousAt.log
      · fun_prop
      · simpa using norm_ne_zero_iff.mpr hz0
    have hl := hcl.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hF := ((ht.neg.mul_const A).add (ht.mul hl)).sub hlog
    simp only [neg_zero,zero_mul,zero_add,sub_zero] at hF
    exact hF.eventually_ne hzr.symm
  filter_upwards [self_mem_nhdsWithin,havoid] with ν hν ha Z hZ hA
  change 0 < ν at hν
  intro hz
  have hroot : -(ν:ℂ)*exteriorAnalyticRho Z ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz)
  have he := low_frequency_amplitude_sheet_scaled_real_equation hν Z hZ
  rw [hA] at he
  exact ha _ hroot he.symm

end RWZ
