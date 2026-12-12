import RWZ.PhysicalIncidenceFrequency
import RWZ.PhysicalIncidenceProjectorBanks
import RWZ.JostCircleBounds
import RWZ.CommonCircleGeometry

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric ExteriorJost PhysicalIncidenceProjector
open scoped Topology

/-- Literal regularized actual right-bank coefficient, before assigning
its continuous extension at a horizon resonance. -/
noncomputable def rawS (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) : ℂ :=
  factor s*PhysicalIncidence.Ainc p ell hell 1 s

/-- The SAME actual right-bank germ. The one-sided filter is nontrivial
on the closed bank; at a resonance this is not the raw assigned product. -/
noncomputable def valueS (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) : ℂ :=
  limUnder (𝓝[rayDampingDomain 1] s) (rawS p ell hell)

noncomputable def value (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (k : ℂ) : ℂ :=
  valueS p ell hell (-Complex.I*k)

theorem damping_plus (s : ℂ) : (damping s 1).re = -s.im := by
  simp [damping,speed,Complex.mul_re]

theorem rawS_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.im < 0) : AnalyticAt ℂ (rawS p ell hell) s := by
  have hd : s ∈ rayDampingDomain 1 := by change 0 < (damping s 1).re; rw [damping_plus]; linarith
  exact (by unfold factor; fun_prop : AnalyticAt ℂ factor s).mul
    (PhysicalIncidence.Ainc_strict_analytic p ell hell (Or.inl rfl) s hd)

theorem valueS_eq_raw (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.im < 0) : valueS p ell hell s=rawS p ell hell s := by
  have hd : 0 ≤ (damping s 1).re := by rw [damping_plus]; linarith
  haveI := strict_boundary_filter_neBot (Or.inl rfl) hd
  exact ((rawS_analytic p ell hell hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem valueS_eq_raw_nonresonant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.im ≤ 0) (hs0 : s ≠ 0) (hn : HorizonNonresonant s) :
    valueS p ell hell s=rawS p ell hell s := by
  have hd : 0 ≤ (damping s 1).re := by rw [damping_plus]; linarith
  haveI := strict_boundary_filter_neBot (Or.inl rfl) hd
  have hc := (PhysicalIncidence.coefficients_closed_continuous_at p ell hell
    (Or.inl rfl) hs0 hd hn).1
  have hf : Continuous factor := by unfold factor; fun_prop
  have hh := (hf.continuousWithinAt.mul hc).mono (ContinuedUP.strict_subset_closed 1)
  exact hh.tendsto.limUnder_eq

theorem valueS_eq_raw_eventually (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.im < 0) : valueS p ell hell =ᶠ[𝓝 s] rawS p ell hell := by
  filter_upwards [(isOpen_lt (by fun_prop : Continuous Complex.im) continuous_const).mem_nhds hs]
    with t ht
  exact valueS_eq_raw p ell hell ht

theorem valueS_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.im < 0) : AnalyticAt ℂ (valueS p ell hell) s :=
  (rawS_analytic p ell hell hs).congr (valueS_eq_raw_eventually p ell hell hs).symm

theorem value_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {k : ℂ} (hk : 0 < k.re) : AnalyticAt ℂ (value p ell hell) k := by
  have hs : (-Complex.I*k).im < 0 := by simpa [Complex.mul_im] using neg_neg_of_pos hk
  exact (valueS_analytic p ell hell hs).comp (f:=fun z : ℂ => -Complex.I*z) (by fun_prop)

/-- Literal physical normalization s=-ik, k=is, including the exponential
sign. The strict bank is the ordinary product, not a substitute family. -/
theorem value_eq_actual (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {k : ℂ} (hk : 0 < k.re) : value p ell hell k=
      (1-Complex.exp (-(4*Real.pi:ℂ)*k))*PhysicalIncidence.Ainc p ell hell 1 (-Complex.I*k) := by
  unfold value
  rw [valueS_eq_raw p ell hell (by simpa [Complex.mul_im] using neg_neg_of_pos hk)]
  unfold rawS factor
  congr 3
  ring_nf
  simp only [Complex.I_sq]
  ring

end RWZ.RegularizedIncidenceQuadrant
