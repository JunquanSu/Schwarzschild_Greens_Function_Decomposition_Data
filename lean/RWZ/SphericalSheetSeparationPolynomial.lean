import RWZ.SphericalSheetSeparationRoot
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace RWZ
open Filter Set Polynomial
open scoped Topology

theorem spherical_sheet_root_factor (A : ℝ) {r : ℂ}
    (hr0 : r ≠ 0) (hrr : r.re ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ z : ℂ, sphericalSheetConstraint A ν z →
        c*(1+‖z‖) ≤ ‖z-r‖ := by
  obtain ⟨δ,hδ,he⟩ := spherical_sheet_root_separation A hr0 hrr
  have hden : 0 < δ+1+‖r‖ := by positivity
  refine ⟨δ/(δ+1+‖r‖),div_pos hδ hden,?_⟩
  filter_upwards [he] with ν hν z hz
  have hd := hν z hz
  have ht : ‖z‖ ≤ ‖z-r‖+‖r‖ := by
    calc
      _ = ‖(z-r)+r‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_le_mul_of_nonneg_left ht hδ.le,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ 1+‖r‖ by positivity)]

theorem spherical_sheet_multiset_lower (A : ℝ) (rs : Multiset ℂ)
    (hr0 : ∀ r ∈ rs, r ≠ 0) (hrr : ∀ r ∈ rs, r.re ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ z : ℂ, sphericalSheetConstraint A ν z →
        c*(1+‖z‖)^rs.card ≤ (rs.map (fun r => ‖z-r‖)).prod := by
  classical
  induction rs using Multiset.induction_on with
  | empty =>
    refine ⟨1,by norm_num,Filter.Eventually.of_forall ?_⟩
    intro ν z hz
    simp
  | @cons r rs ih =>
    obtain ⟨c,hc,hce⟩ := spherical_sheet_root_factor A
      (hr0 r (Multiset.mem_cons_self _ _)) (hrr r (Multiset.mem_cons_self _ _))
    obtain ⟨d,hd,hde⟩ := ih
      (fun r hr => hr0 r (Multiset.mem_cons_of_mem hr))
      (fun r hr => hrr r (Multiset.mem_cons_of_mem hr))
    refine ⟨c*d,mul_pos hc hd,?_⟩
    filter_upwards [hce,hde] with ν hνc hνd z hz
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons]
    calc
      _ = (c*(1+‖z‖))*(d*(1+‖z‖)^rs.card) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul (hνc z hz) (hνd z hz) (by positivity) (norm_nonneg _)

private theorem norm_product_differences (rs : Multiset ℂ) (z : ℂ) :
    ‖(rs.map (fun r => z-r)).prod‖ = (rs.map (fun r => ‖z-r‖)).prod := by
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons r rs ih => simpa only [Multiset.map_cons,Multiset.prod_cons,norm_mul] using congrArg (fun t => ‖z-r‖*t) ih

/-- A uniform normalized lower bound, not just nonvanishing. The caller
must prove imaginary-axis root exclusion; the actual inverse-log constraint
is retained explicitly and will be derived for the physical sheet. -/
theorem spherical_sheet_polynomial_lower (A : ℝ) (P : ℂ[X])
    (hp : P.Monic) (hi : ∀ y : ℝ, P.eval ((y:ℂ)*Complex.I) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ z : ℂ, sphericalSheetConstraint A ν z →
        c*(1+‖z‖)^P.natDegree ≤ ‖P.eval z‖ := by
  classical
  have hrr : ∀ r ∈ P.roots, r.re ≠ 0 := by
    intro r hr hre
    have hf : r=(r.im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [hre]
    have he := Polynomial.isRoot_of_mem_roots hr
    rw [hf] at he
    exact hi r.im he
  have hr0 : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr he
    exact hrr r hr (by simp [he])
  obtain ⟨c,hc,he⟩ := spherical_sheet_multiset_lower A P.roots hr0 hrr
  have hcard : P.roots.card=P.natDegree :=
    by simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with ν hν z hz
  have hprod : P.eval z = (P.roots.map (fun r => z-r)).prod := by
    conv_lhs => rw [←Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard]
    simp only [Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [hprod,norm_product_differences]
  simpa only [hcard] using hν z hz

end RWZ
