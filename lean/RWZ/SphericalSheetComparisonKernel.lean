import RWZ.SphericalSheetComparisonContinuity

namespace RWZ.SphericalSheetComparison
open Complex Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval

def line (A σ t : ℝ) : ℂ := (A:ℂ)+(σ*t:ℝ)*Complex.I

theorem line_re (A σ t : ℝ) : (line A σ t).re=A := by simp [line]

theorem line_abs_im (A : ℝ) {σ t : ℝ} (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    |(line A σ t).im|=t := by
  rcases hσ with rfl|rfl <;> simp [line,abs_of_nonneg ht]

noncomputable def kernel (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  ∫ v in t..max t u,(reference ell ν (line A σ u)/reference ell ν (line A σ v))^2

/-- The two spatial FTC integrations each contribute v=i sigma. This
signed path kernel retains v²=-1, unlike copying a real-axis sign. -/
noncomputable def pathKernel (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  ((σ:ℂ)*Complex.I)^2*kernel ell ν A σ t u

theorem path_kernel_eq_neg (ell : ℕ) (ν A t u : ℝ) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) :
    pathKernel ell ν A σ t u = -kernel ell ν A σ t u := by
  rcases hσ with rfl|rfl <;> simp [pathKernel,mul_pow]

/-- Genuine integrability on every finite cutoff interval, from the
continuous actual reference and derived global line nonvanishing. This
prevents reading a bound on a default nonintegrable integral as evidence. -/
theorem actual_kernel_integrable (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ t u : ℝ,
      IntervalIntegrable (fun v =>
        (reference ell ν (line A σ u)/reference ell ν (line A σ v))^2)
        volume t (max t u) := by
  filter_upwards [actual_reference_nonzero ell A hA] with ν hν σ t u
  have hc : Continuous (fun v =>
      (reference ell ν (line A σ u)/reference ell ν (line A σ v))^2) :=
    (continuous_const.div (reference_vertical_continuous ell ν A σ hA)
      (fun v => hν _ (line_re _ _ _))).pow 2
  exact hc.intervalIntegrable _ _

theorem actual_kernel_bound (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ, 0≤t →
        ‖kernel ell ν A σ t u‖ ≤ B*max (u-t) 0 ∧
        ‖pathKernel ell ν A σ t u‖ ≤ B*max (u-t) 0 := by
  obtain ⟨B,hB,he⟩ := actual_reference_ratio ell A hA
  refine ⟨B^2,pow_pos hB _,?_⟩
  filter_upwards [he] with ν hν σ hσ t u ht
  have hb : ‖kernel ell ν A σ t u‖ ≤ B^2*max (u-t) 0 := by
    by_cases htu : t≤u
    · rw [kernel,max_eq_right htu,max_eq_left (sub_nonneg.mpr htu)]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=t) (b:=u) (C:=B^2)
        (f:=fun v => (reference ell ν (line A σ u)/reference ell ν (line A σ v))^2)
        (fun v hv => by
          rw [uIoc_of_le htu] at hv
          have hv0 : 0≤v := ht.trans hv.1.le
          have hu0 : 0≤u := ht.trans htu
          have hh := hν (line A σ v) (line A σ u) (line_re _ _ _) (line_re _ _ _)
            (by simpa only [line_abs_im A hσ hv0,line_abs_im A hσ hu0] using hv.2)
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hh 2)
      simpa only [abs_of_nonneg (sub_nonneg.mpr htu)] using hn
    · rw [kernel,max_eq_left (le_of_not_ge htu),integral_same]
      simp only [norm_zero]
      positivity
  refine ⟨hb,?_⟩
  rw [path_kernel_eq_neg ell ν A t u hσ,norm_neg]
  exact hb

end RWZ.SphericalSheetComparison
