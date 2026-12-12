import RWZ.SphericalVolterraPrimitiveGerm

namespace RWZ.SphericalVolterraPrimitive
open Complex Set Filter
open scoped Topology

noncomputable def kernelUnit (ell : ℕ) : ℂ→ℂ := dslope (kernel ell) 0
noncomputable def kernelRemainder (ell : ℕ) : ℂ→ℂ := dslope (dslope (kernelUnit ell) 0) 0

theorem kernel_analytic (ell : ℕ) (hell : 1≤ell) : AnalyticAt ℂ (kernel ell) 0 := by
  obtain ⟨J,hJ,hk,_,_⟩ := kernel_unit_exists ell hell
  exact (analyticAt_id.mul hJ).congr hk.symm

theorem kernel_unit_analytic (ell : ℕ) (hell : 1≤ell) : AnalyticAt ℂ (kernelUnit ell) 0 :=
  analytic_dslope_zero (kernel_analytic ell hell)

theorem kernel_factor (ell : ℕ) (w : ℂ) : kernel ell w=w*kernelUnit ell w := by
  exact congrFun (factor_dslope_zero (kernel_zero ell)) w

theorem kernel_unit_jet (ell : ℕ) (hell : 1≤ell) :
    kernelUnit ell 0=1/((2*ell+1:ℕ):ℂ) ∧ deriv (kernelUnit ell) 0=0 := by
  obtain ⟨J,hJ,hk,h0,h1⟩ := kernel_unit_exists ell hell
  have he : kernelUnit ell=ᶠ[𝓝[≠] (0:ℂ)] J := by
    filter_upwards [hk.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw0
    change w≠0 at hw0
    rw [kernel_factor] at hw
    exact mul_left_cancel₀ hw0 hw
  have he' : kernelUnit ell=ᶠ[𝓝 (0:ℂ)] J := ((kernel_unit_analytic ell hell).frequently_eq_iff_eventually_eq hJ).mp he.frequently
  refine ⟨he'.eq_of_nhds.trans h0,?_⟩
  exact (((kernel_unit_analytic ell hell).differentiableAt.hasDerivAt.congr_of_eventuallyEq
    he'.symm).unique hJ.differentiableAt.hasDerivAt).trans h1

theorem kernel_remainder_analytic (ell : ℕ) (hell : 1≤ell) :
    AnalyticAt ℂ (kernelRemainder ell) 0 :=
  analytic_dslope_zero (analytic_dslope_zero (kernel_unit_analytic ell hell))

/-- Exact analytic cubic remainder. This is stronger than an unquantified O(w³). -/
theorem kernel_cubic_remainder (ell : ℕ) (hell : 1≤ell) (w : ℂ) :
    kernel ell w=w/((2*ell+1:ℕ):ℂ)+w^3*kernelRemainder ell w := by
  obtain ⟨h0,h1⟩ := kernel_unit_jet ell hell
  have hs0 : dslope (kernelUnit ell) 0 0=0 := by rw [dslope_same,h1]
  have hs := congrFun (factor_dslope_zero hs0) w
  have h := sub_smul_dslope (kernelUnit ell) 0 w
  rw [sub_zero,smul_eq_mul,h0,hs] at h
  rw [kernel_factor]
  dsimp [kernelRemainder] at *
  linear_combination -w*h

/-- Laurent principal part of the actual free kernel divided by w². -/
theorem kernel_div_square (ell : ℕ) (hell : 1≤ell) {w : ℂ} (hw : w≠0) :
    kernel ell w/w^2=(1/((2*ell+1:ℕ):ℂ))/w+w*kernelRemainder ell w := by
  rw [kernel_cubic_remainder ell hell]
  have hd : 2*(ell:ℂ)+1≠0 := by exact_mod_cast (by omega : 2*ell+1≠0)
  field_simp [hw,hd]
  ring

/-- There is NO w^-1 term after the double pole; this records residue zero
without incorrectly testing w*(K/w³), which still has a simple pole. -/
theorem kernel_div_cube (ell : ℕ) (hell : 1≤ell) {w : ℂ} (hw : w≠0) :
    kernel ell w/w^3=(1/((2*ell+1:ℕ):ℂ))/w^2+kernelRemainder ell w := by
  rw [kernel_cubic_remainder ell hell]
  have hd : 2*(ell:ℂ)+1≠0 := by exact_mod_cast (by omega : 2*ell+1≠0)
  field_simp [hw,hd]
  ring

end RWZ.SphericalVolterraPrimitive
