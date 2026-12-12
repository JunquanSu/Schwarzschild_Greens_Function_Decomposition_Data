import RWZ.SpectralContourCompletionLimits
import RWZ.NIAGlobalLimits
import RWZ.SpectralContourRefinementResidueSum

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

/-- Literal actual full-cut jump versus the already Fourier-normalized
NIA density. No second Fourier denominator may be inserted downstream. -/
theorem actual_full_cut_normalization (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y v : ℝ) :
    cutJump p ell hell T X Y v=(2*Real.pi:ℂ)*I*
      NIAHighFrequency.rawTimeDensity p ell hell v X Y T := by
  unfold cutJump NIAHighFrequency.rawTimeDensity niaGreenJump
  rw [←Complex.ofReal_exp]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Genuine ordinary integrability through EVERY positive middle
frequency, including AS and assigned lattice centers, is inherited from
the actual full-jump theorem, not from separate singular bank traces. -/
theorem actual_full_cut_interval_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : 0<b) :
    IntervalIntegrable (cutJump p ell hell T X Y) volume a b := by
  have hi := NIAGlobal.actual_raw_finite_integrable p ell hell T X Y hb
  have hi' : IntegrableOn (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) (Ioc a b) :=
    hi.mono_set (fun _ hv => ⟨ha.trans_lt hv.1,hv.2⟩)
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi'
  have he : cutJump p ell hell T X Y=(fun v : ℝ => ((2*Real.pi:ℂ)*I)*
      NIAHighFrequency.rawTimeDensity p ell hell v X Y T) := by
    funext v
    exact actual_full_cut_normalization p ell hell T X Y v
  rw [he]
  exact hI.const_mul ((2*Real.pi:ℂ)*I)

/-- The +i dk/orientation coefficient in the finite clockwise Cauchy
equation becomes MINUS 2pi times the existing normalized full NIA. -/
theorem actual_oriented_full_cut_integral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y a b : ℝ) :
    I*(∫v in a..b,cutJump p ell hell T X Y v)=
      -(2*Real.pi:ℂ)*(∫v in a..b,NIAHighFrequency.rawTimeDensity p ell hell v X Y T) := by
  simp_rw [actual_full_cut_normalization]
  rw [intervalIntegral.integral_const_mul]
  have hc : I*((2*Real.pi:ℂ)*I)= -(2*Real.pi:ℂ) := by
    calc
      _=(2*Real.pi:ℂ)*(I*I) := by ring
      _=_ := by simp
  rw [←mul_assoc,hc]

/-- Physical late FULL-jump joint limit in the exact orientation used
by the finite spectral identity. Mixed direct components are excluded. -/
theorem actual_oriented_full_cut_joint_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    Tendsto (fun q : ℝ×ℝ => I*(∫v in q.2..q.1,cutJump p ell hell T X Y v))
      (atTop ×ˢ 𝓝[>] (0:ℝ))
      (𝓝 (-(2*Real.pi:ℂ)*(∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T))) := by
  have h := (NIAGlobal.actual_full_NIA_joint_limit p ell hell hX hY
    (show NIAHighFrequency.spatialBudget X Y<T from hT)).const_mul (-(2*Real.pi:ℂ))
  exact h.congr' (Eventually.of_forall (fun q : ℝ×ℝ =>
    (actual_oriented_full_cut_integral p ell hell T X Y q.2 q.1).symm))

end RWZ.SpectralContourCompletion
