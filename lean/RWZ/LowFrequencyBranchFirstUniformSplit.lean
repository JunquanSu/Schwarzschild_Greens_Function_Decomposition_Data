import RWZ.LowFrequencyBranchFirstUniformLog

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable def finiteFirst (ell : ℕ) (A σ t T : ℝ) : ℂ :=
  ∫ u in t..T,deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ u

noncomputable def finiteDifference (ell : ℕ) (ν A σ t T : ℝ) : ℂ :=
  ∫ u in t..T,Forcing.zeroProfileDensity ell ν A σ t u-Forcing.zeroProfileDensity ell 0 A σ t u

theorem actual_finite_difference_identity (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ t T : ℝ,t≤T →
      finiteDifference ell ν A σ t T=
        (∫ u in t..T,Near.error ell ν A σ t u)+(-(ν:ℂ))*finiteFirst ell A σ t T := by
  filter_upwards [Near.actual_near_error_interval_integrable ell hell hA hσ] with ν herr
  intro t T htT
  have hD : IntervalIntegrable (fun u : ℝ =>
      deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) volume t T :=
    ((Near.actual_weighted_first_continuousOn ell hell hA hσ t).mono
      (show Icc t T ⊆ Ici t from fun _ h => h.1)).intervalIntegrable_of_Icc htT
  have hfun : (fun u : ℝ => Forcing.zeroProfileDensity ell ν A σ t u-
      Forcing.zeroProfileDensity ell 0 A σ t u)=
      (fun u => Near.error ell ν A σ t u+(-(ν:ℂ))*
        (deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
          lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)) := by
    funext u
    dsimp [Forcing.zeroProfileDensity,Near.error]
    ring
  unfold finiteDifference finiteFirst
  rw [hfun,intervalIntegral.integral_add (herr t T htT) (hD.const_mul _),intervalIntegral.integral_const_mul]

theorem actual_forcing_split (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ t T : ℝ,0≤t → t≤T →
      Matched.actualForcing ell ν A σ t=finiteDifference ell ν A σ t T+
        (∫ u : ℝ in Ioi T,Forcing.zeroProfileDensity ell ν A σ t u)-
        ∫ u : ℝ in Ioi T,Forcing.zeroProfileDensity ell 0 A σ t u := by
  obtain ⟨C,_hC,htails⟩ := actual_density_uniform_tails ell hell hA hσ
  filter_upwards [htails] with ν hν
  intro t T ht htT
  have hn := (hν t t ht le_rfl).1.1
  have hz := (hν t t ht le_rfl).2.1
  have hnI : IntervalIntegrable (Forcing.zeroProfileDensity ell ν A σ t) volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mpr
      (hn.mono_set (show Ioc t T ⊆ Ioi t from fun _ h => h.1))
  have hzI : IntervalIntegrable (Forcing.zeroProfileDensity ell 0 A σ t) volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).mpr
      (hz.mono_set (show Ioc t T ⊆ Ioi t from fun _ h => h.1))
  unfold Matched.actualForcing finiteDifference
  rw [Matched.ordinary_tail_split htT hn,Matched.ordinary_tail_split htT hz,
    intervalIntegral.integral_sub hnI hzI]
  ring

theorem actual_near_divided_error_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ r D : ℝ,0<r ∧ 0<D ∧ ∀ ν t T : ℝ,0<ν → 0≤t → t≤T → ν*(1+T)≤r →
      ‖(∫ u in t..T,Near.error ell ν A σ t u)/(-(ν:ℂ))‖≤D*ν*(T-t) := by
  obtain ⟨r,D,hr,hD,herror⟩ := Near.actual_nia_weighted_near_bound ell hell hA hσ
  refine ⟨r,D,hr,hD,fun ν t T hν ht htT hsmall => ?_⟩
  have hbound : ∀ u∈Ι t T,‖Near.error ell ν A σ t u‖≤D*ν^2 := by
    intro u hu
    rw [uIoc_of_le htT] at hu
    have hu0 : 0≤u := ht.trans hu.1.le
    apply herror u hu0 t ⟨ht,hu.1.le⟩ ν hν.le
    apply (le_div_iff₀ (by linarith : 0<1+u)).mpr
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hu.2 1) hν.le).trans hsmall
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr htT)] at hi
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
  exact (div_le_div_of_nonneg_right hi hν.le).trans_eq (by field_simp [hν.ne'];ring)

end RWZ.LowFrequencyBranchFirst.Uniform
