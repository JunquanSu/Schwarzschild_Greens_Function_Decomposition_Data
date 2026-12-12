import RWZ.QuadrantMaximumBarrier

namespace RWZ
open Real Complex Set Filter Metric Bornology
open scoped Topology

def fourthQuadrantOutside (a : ℝ) : Set ℂ := {k | 0<k.re ∧ k.im<0 ∧ a<‖k‖}
def closedFourthQuadrantOutside (a : ℝ) : Set ℂ := {k | 0≤k.re ∧ k.im≤0 ∧ a≤‖k‖}

noncomputable def quadrantPenalizedError (f : ℂ → ℂ) (c : ℂ) (A M r η : ℝ) (k : ℂ) : ℂ :=
  c*f k-(A:ℂ)-(M*r:ℝ)*((1-Complex.I)/k)-(η:ℂ)*((1+Complex.I)*k)

theorem quadrant_penalty_diffCont_of_annulus {f : ℂ → ℂ} {r R : ℝ}
    (hfp : DiffContOnCl ℂ f (fourthQuadrantAnnulus r R)) (hr : 0<r)
    (c : ℂ) (A M η : ℝ) :
    DiffContOnCl ℂ (quadrantPenalizedError f c A M r η) (fourthQuadrantAnnulus r R) := by
  have hi : DiffContOnCl ℂ (fun k : ℂ => k) (fourthQuadrantAnnulus r R) :=
    differentiable_id.diffContOnCl
  have hinv := hi.inv (fun k hk => by
    have hb := (fourth_quadrant_annulus_closure_subset r R hk).2.2.1
    intro he
    rw [he,norm_zero] at hb
    linarith only [hr,hb])
  have hh : DiffContOnCl ℂ (fun k : ℂ => (1-Complex.I)/k) (fourthQuadrantAnnulus r R) := by
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.inv_apply,div_eq_mul_inv] using
      hinv.const_smul (1-Complex.I)
  have hl : DiffContOnCl ℂ (fun k : ℂ => (1+Complex.I)*k) (fourthQuadrantAnnulus r R) := by
    simpa only [Pi.smul_apply,smul_eq_mul] using hi.const_smul (1+Complex.I)
  simpa only [quadrantPenalizedError,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
    (((hfp.const_smul c).sub_const (A:ℂ)).sub (hh.const_smul ((M*r:ℝ):ℂ))).sub
      (hl.const_smul (η:ℂ))

theorem quadrant_penalty_diffCont {f : ℂ → ℂ} {a r R : ℝ}
    (hf : DifferentiableOn ℂ f (fourthQuadrantOutside a))
    (hc : ContinuousOn f (closedFourthQuadrantOutside a)) (har : a≤r) (hr : 0<r)
    (c : ℂ) (A M η : ℝ) :
    DiffContOnCl ℂ (quadrantPenalizedError f c A M r η) (fourthQuadrantAnnulus r R) := by
  apply quadrant_penalty_diffCont_of_annulus ?_ hr c A M η
  constructor
  · apply hf.mono
    intro k hk
    exact ⟨hk.1,hk.2.1,har.trans_lt hk.2.2.1⟩
  · apply hc.mono
    intro k hk
    have hb := fourth_quadrant_annulus_closure_subset r R hk
    exact ⟨hb.1,hb.2.1,har.trans hb.2.2.1⟩

theorem quadrant_penalty_real (f : ℂ → ℂ) (c : ℂ) (A M r η : ℝ) (k : ℂ) :
    (quadrantPenalizedError f c A M r η k).re=
      (c*f k).re-A-M*r*((1-Complex.I)/k).re-η*(k.re-k.im) := by
  unfold quadrantPenalizedError
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,fourth_quadrant_linear_real]
  norm_num

theorem phase_real_le_norm {c z : ℂ} (hc : ‖c‖≤1) : (c*z).re≤‖z‖ := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg z)).trans_eq (one_mul _)

end RWZ
