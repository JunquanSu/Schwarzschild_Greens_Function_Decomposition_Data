import RWZ.PolynomialImaginaryConeBoundRoot

namespace RWZ.PolynomialImaginaryConeBound
open Complex Polynomial

noncomputable def factorProduct (rs : Multiset ℂ) : ℝ := (rs.map rootScale).prod

theorem factorProduct_pos (rs : Multiset ℂ) (hr : ∀z∈rs,z.re≠0) :
    0<factorProduct rs := by
  induction rs using Multiset.induction_on with
  | empty => simp [factorProduct]
  | @cons z rs ih =>
    have hz := rootScale_pos (hr z (Multiset.mem_cons_self _ _))
    have hs := ih (fun r h => hr r (Multiset.mem_cons_of_mem h))
    simpa only [factorProduct,Multiset.map_cons,Multiset.prod_cons] using mul_pos hz hs

/-- The cone width is the finite minimum of the individual root scales,
with initial width1/2. Root multiplicity is retained in the product. -/
theorem multiset_lower (rs : Multiset ℂ) (hr : ∀z∈rs,z.re≠0) :
    ∃δ : ℝ,0<δ ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      factorProduct rs*(1+‖w‖)^rs.card≤‖(rs.map (fun z => w-z)).prod‖ := by
  induction rs using Multiset.induction_on with
  | empty =>
    refine ⟨1/2,by norm_num,?_⟩
    intro w hw
    simp [factorProduct]
  | @cons z rs ih =>
    obtain ⟨δ,hδ,hd⟩ := ih (fun r h => hr r (Multiset.mem_cons_of_mem h))
    have hz := rootScale_pos (hr z (Multiset.mem_cons_self _ _))
    refine ⟨min (rootScale z) δ,lt_min hz hδ,?_⟩
    intro w hw
    have hzw : |w.re|≤rootScale z*(1+‖w‖) :=
      hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hsw : |w.re|≤δ*(1+‖w‖) :=
      hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have he := mul_le_mul (root_distance (hr z (Multiset.mem_cons_self _ _)) w hzw)
      (hd w hsw) (mul_nonneg (factorProduct_pos rs (fun r h => hr r (Multiset.mem_cons_of_mem h))).le
        (by positivity)) (norm_nonneg _)
    simpa only [factorProduct,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,norm_mul,pow_succ,
      mul_assoc,mul_left_comm,mul_comm] using he

theorem roots_real_ne_zero (P : ℂ[X]) (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) :
    ∀z∈P.roots,z.re≠0 := by
  intro z hz he
  have hzi : z=Complex.I*(z.im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,he]
  have hp := Polynomial.isRoot_of_mem_roots hz
  rw [hzi] at hp
  exact hi z.im hp

/-- Actual finite formula for the lower-bound coefficient. This is generic
polynomial data, not a physical matching or numerical fitting constant. -/
noncomputable def lowerCoefficient (P : ℂ[X]) : ℝ := ‖P.leadingCoeff‖*factorProduct P.roots

theorem lowerCoefficient_pos (P : ℂ[X]) (hp : P≠0)
    (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) : 0<lowerCoefficient P :=
  mul_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
    (factorProduct_pos _ (roots_real_ne_zero P hi))

/-- General nonzero complex polynomial: no monic or desired lower bound
premise. The leading-coefficient norm and all root multiplicities remain. -/
theorem lower_bound_with_coefficient (P : ℂ[X]) (hp : P≠0)
    (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) :
    ∃δ : ℝ,0<δ ∧0<lowerCoefficient P ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      lowerCoefficient P*(1+‖w‖)^P.natDegree≤‖P.eval w‖ := by
  obtain ⟨δ,hδ,hd⟩ := multiset_lower P.roots (roots_real_ne_zero P hi)
  have hcard : P.roots.card=P.natDegree :=
    by simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  refine ⟨δ,hδ,lowerCoefficient_pos P hp hi,?_⟩
  intro w hw
  rw [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits P),norm_mul]
  calc
    _=‖P.leadingCoeff‖*(factorProduct P.roots*(1+‖w‖)^P.roots.card) := by
      rw [hcard]
      unfold lowerCoefficient
      ring
    _≤_ := mul_le_mul_of_nonneg_left (hd w hw) (norm_nonneg _)

end RWZ.PolynomialImaginaryConeBound
