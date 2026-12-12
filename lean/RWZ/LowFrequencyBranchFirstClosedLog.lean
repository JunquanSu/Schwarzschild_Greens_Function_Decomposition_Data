import RWZ.LowFrequencyBranchFirstClosedCurve

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- The actual exterior inverse fixes the upper/lower radial signs.
This is derived from Im(rho)+arg(rho-1)=sigma*u, not an assigned lift. -/
theorem actual_outer_radial_imaginary {A σ u : ℝ} (hA : 0 < A)
    (hσ : σ=1 ∨ σ= -1) (hu : Real.pi+1 ≤ u) :
    (σ=1 ∧ 0 < (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)).im) ∨
      (σ= -1 ∧ (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)).im < 0) := by
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hi := (exterior_analytic_inverse (exteriorRayPoint A 0 σ u) (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).2
  have hZi : (exteriorRayPoint A 0 σ u).im=σ*u := by simp [exteriorRayPoint]
  change r+Complex.log (r-1)=exteriorRayPoint A 0 σ u at hi
  have him : r.im+Complex.arg (r-1)=σ*u := by
    simpa only [Complex.add_im,Complex.log_im,hZi] using congrArg Complex.im hi
  rcases hσ with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    change 0 < r.im
    have ha := Complex.arg_le_pi (r-1)
    norm_num only [one_mul] at him
    linarith
  · right
    refine ⟨rfl,?_⟩
    change r.im < 0
    have ha := Complex.neg_pi_lt_arg (r-1)
    norm_num only [neg_one_mul] at him
    linarith

/-- Exact ACTUAL principal-log bank dictionary for s=-nu. The two
rotations differ by 2*pi*i; no physical branch coefficient is inferred
until the actual common first remainder and resolvent response exist. -/
theorem actual_outer_log_dictionary {A σ ν u : ℝ} (hA : 0 < A)
    (hσ : σ=1 ∨ σ= -1) (hν : 0 < ν) (hu : Real.pi+1 ≤ u) :
    Complex.log (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))=
      (Real.log ν:ℂ)+Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))-
        ((σ*Real.pi:ℝ):ℂ)*Complex.I := by
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hr : r≠0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  have heq : -(ν:ℂ)*r=(ν:ℂ)*(-r) := by ring
  change Complex.log (-(ν:ℂ)*r)=(Real.log ν:ℂ)+Complex.log r-((σ*Real.pi:ℝ):ℂ)*Complex.I
  rw [heq,Complex.log_ofReal_mul hν (neg_ne_zero.mpr hr)]
  rcases actual_outer_radial_imaginary hA hσ hu with ⟨hσ1,him⟩|⟨hσ1,him⟩
  · rw [hσ1]
    unfold Complex.log
    rw [norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    push_cast
    ring
  · rw [hσ1]
    unfold Complex.log
    rw [norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
    push_cast
    ring

end RWZ.LowFrequencyBranchFirst.FreePath
