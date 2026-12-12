import RWZ.SpectralContourPoleMeromorphic

namespace RWZ.SpectralContourPole
open Set Filter Metric Complex Finset FormalMultilinearSeries
open scoped Topology BigOperators

/-- Repeated divided difference, with its true derivative value filled
at the expansion center. -/
noncomputable def taylorTail (g : ℂ→ℂ) (a : ℂ) (n : ℕ) : ℂ→ℂ :=
  (Function.swap dslope a)^[n] g

theorem taylorTail_analytic {g : ℂ→ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (n : ℕ) :
    AnalyticAt ℂ (taylorTail g a n) a :=
  (hg.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n).analyticAt

theorem taylorTail_coefficient {g : ℂ→ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (n : ℕ) :
    taylorTail g a n a=iteratedDeriv n g a/(n.factorial:ℂ) := by
  have hp : HasFPowerSeriesAt g
      (ofScalars ℂ (fun j => iteratedDeriv j g a/(j.factorial:ℂ))) a := hg.hasFPowerSeriesAt
  have hs := hp.has_fpower_series_iterate_dslope_fslope n
  have h := hs.coeff_zero (fun _=>1)
  simpa only [taylorTail,FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,one_smul,
    FormalMultilinearSeries.coeff_iterate_fslope,zero_add,FormalMultilinearSeries.coeff_ofScalars] using h.symm

/-- Exact finite division; no convergence or infinite-series exchange
is needed. This identity holds even away from the Taylor disk. -/
theorem finite_taylor_division (g : ℂ→ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :
    g z=(∑ j∈range n,taylorTail g a j a*(z-a)^j)+(z-a)^n*taylorTail g a n z := by
  induction n with
  | zero => simp [taylorTail]
  | succ n ih =>
    have hd : (z-a)*taylorTail g a (n+1) z=taylorTail g a n z-taylorTail g a n a := by
      simpa only [taylorTail,Function.iterate_succ_apply',smul_eq_mul] using
        sub_smul_dslope (taylorTail g a n) a z
    calc
      _=(∑ j∈range n,taylorTail g a j a*(z-a)^j)+(z-a)^n*taylorTail g a n z := ih
      _=_ := by
        rw [Finset.sum_range_succ,pow_succ]
        linear_combination -(z-a)^n*hd

/-- Derived finite Laurent principal part with an analytic remainder.
Every coefficient is a derivative/factorial of the actual pole-cleared
numerator. The original assigned center value plays no role. -/
theorem meromorphic_principal_part {f : ℂ→ℂ} {a : ℂ} (hf : MeromorphicAt f a) :
    ∃ (m : ℕ) (h : ℂ→ℂ),
      AnalyticAt ℂ (fun z => (z-a)^(m+1)*f z) a ∧ AnalyticAt ℂ h a ∧
      ∀ z : ℂ,z≠a → f z=
        (∑ j∈range (m+1),
          (iteratedDeriv j (fun w => (w-a)^(m+1)*f w) a/(j.factorial:ℂ))/(z-a)^(m+1-j))+h z := by
  obtain ⟨m,hm⟩ := hf
  let g : ℂ→ℂ := fun z => (z-a)^(m+1)*f z
  have hg : AnalyticAt ℂ g a := by
    have hh : AnalyticAt ℂ (fun z : ℂ => (z-a)*((z-a)^m • f z)) a :=
      (analyticAt_id.sub analyticAt_const).mul hm
    convert hh using 1
    funext z
    simp only [smul_eq_mul,pow_succ]
    ring
  refine ⟨m,taylorTail g a (m+1),hg,taylorTail_analytic hg (m+1),?_⟩
  intro z hz
  have hn : z-a≠0 := sub_ne_zero.mpr hz
  have hterm (j : ℕ) (hj : j∈range (m+1)) :
      taylorTail g a j a*(z-a)^j/(z-a)^(m+1)=
        (iteratedDeriv j g a/(j.factorial:ℂ))/(z-a)^(m+1-j) := by
    rw [taylorTail_coefficient hg j]
    apply (div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hn)).mpr
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.le_of_lt (mem_range.mp hj))]
  calc
    f z=g z/(z-a)^(m+1) := by dsimp [g];field_simp
    _=((∑ j∈range (m+1),taylorTail g a j a*(z-a)^j)+
        (z-a)^(m+1)*taylorTail g a (m+1) z)/(z-a)^(m+1) := by
      rw [←finite_taylor_division]
    _=(∑ j∈range (m+1),(iteratedDeriv j g a/(j.factorial:ℂ))/(z-a)^(m+1-j))+
        taylorTail g a (m+1) z := by
      rw [add_div,Finset.sum_div]
      rw [show (z-a)^(m+1)*taylorTail g a (m+1) z/(z-a)^(m+1)=taylorTail g a (m+1) z by
        field_simp]
      congr 1
      exact sum_congr rfl hterm

end RWZ.SpectralContourPole
