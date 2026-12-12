import RWZ.FrequencyContourMeromorphicKernel
import RWZ.GeneralASWalkEvaluationKernelFiniteParts

namespace RWZ.NIAGlobal
open Set Filter Complex ExteriorJost
open scoped Topology

/-- A nonvacuous one-sided zero germ of a meromorphic function forces
the punctured germ to vanish. This uses isolated zeros, not an assumed
two-bank matching identity. -/
theorem meromorphic_zero_of_side {f : ℂ→ℂ} {a : ℂ} {S : Set ℂ}
    (hf : MeromorphicAt f a) (ha : a∉S) [NeBot (𝓝[S] a)]
    (hz : f=ᶠ[𝓝[S] a] (fun _=>0)) : f=ᶠ[𝓝[≠] a] (fun _=>0) := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hzero|hne
  · exact hzero
  · have hsub : S⊆{a}ᶜ := by
      intro z hzS
      change z≠a
      intro he
      subst z
      exact ha hzS
    have hn := hne.filter_mono (nhdsWithin_mono a hsub)
    obtain ⟨z,hz0,hzn⟩ := (hz.and hn).exists
    exact False.elim (hzn hz0)

theorem as_not_in_side (ell : ℕ) (σ : ℝ) : waeAS ell∉rayDampingDomain σ := by
  simp [waeAS,rayDampingDomain,damping,speed,Complex.mul_re]

theorem actual_AS_germ_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    MeromorphicAt (fun s=>FrequencyContourMeromorphic.germGreen p ell hell σ s X Y) (waeAS ell) := by
  exact FrequencyContourMeromorphic.actual_green_germ_meromorphic p ell hell hσ
    (special_gamma_positive (multipole_L_bound ell hell)) X Y

/-- Extend the actual RW AS chart equality from the genuine physical
side to its meromorphic punctured germ. The raw center is not identified. -/
theorem actual_RW_AS_germ_eq (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    (fun s=>FrequencyContourMeromorphic.germGreen .axial ell hell σ s X Y)
      =ᶠ[𝓝[≠] (waeAS ell)] waeRWGerm ell σ X Y := by
  letI : NeBot (𝓝[rayDampingDomain σ] (waeAS ell)) :=
    strict_boundary_filter_neBot hσ (le_of_eq (wae_as_damping ell hell hσ).symm)
  have hm := (actual_AS_germ_meromorphic .axial ell hell hσ X Y).sub'
    (wae_rw_germ_analytic ell hell hσ X Y).meromorphicAt
  have hz : (fun s=>FrequencyContourMeromorphic.germGreen .axial ell hell σ s X Y-
      waeRWGerm ell σ X Y s)=ᶠ[𝓝[rayDampingDomain σ] (waeAS ell)] (fun _=>0) := by
    filter_upwards [FrequencyContourMeromorphic.actual_bank_neighborhood .axial ell hell hσ
      (special_gamma_positive (multipole_L_bound ell hell)),
      wae_rw_germ_eventually ell hell hσ X Y] with s hG hW
    exact sub_eq_zero.mpr ((hG.2.1 X Y).trans hW.symm)
  have he := meromorphic_zero_of_side hm (as_not_in_side ell σ) hz
  filter_upwards [he] with s hs
  exact sub_eq_zero.mp hs

/-- The actual scaled polar numerator also agrees on the entire
punctured AS germ. This carries the common physical source residue. -/
theorem actual_Z_AS_scaled_germ_eq (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    (fun s=>(s-waeAS ell)*FrequencyContourMeromorphic.germGreen .polar ell hell σ s X Y)
      =ᶠ[𝓝[≠] (waeAS ell)] waePolarNumerator ell σ X Y := by
  letI : NeBot (𝓝[rayDampingDomain σ] (waeAS ell)) :=
    strict_boundary_filter_neBot hσ (le_of_eq (wae_as_damping ell hell hσ).symm)
  have hp : MeromorphicAt (fun s=>(s-waeAS ell)*FrequencyContourMeromorphic.germGreen .polar ell hell σ s X Y)
      (waeAS ell) :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt.mul'
      (actual_AS_germ_meromorphic .polar ell hell hσ X Y)
  have hm := hp.sub' (wae_polar_numerator_analytic ell hell hσ X Y).meromorphicAt
  have hz : (fun s=>(s-waeAS ell)*FrequencyContourMeromorphic.germGreen .polar ell hell σ s X Y-
      waePolarNumerator ell σ X Y s)=ᶠ[𝓝[rayDampingDomain σ] (waeAS ell)] (fun _=>0) := by
    filter_upwards [FrequencyContourMeromorphic.actual_bank_neighborhood .polar ell hell hσ
      (special_gamma_positive (multipole_L_bound ell hell)),
      wae_polar_numerator_eventually ell hell hσ X Y] with s hG hW
    apply sub_eq_zero.mpr
    rw [hG.2.1 X Y]
    exact hW.symm
  have he := meromorphic_zero_of_side hm (as_not_in_side ell σ) hz
  filter_upwards [he] with s hs
  exact sub_eq_zero.mp hs

end RWZ.NIAGlobal
