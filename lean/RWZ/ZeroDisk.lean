import RWZ.CauchyRemainder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! Quantitative local zero construction for the QNM-disk consumer.
This is a conditional analytic instrument, not a physical matching theorem.
The pinned mathlib has no Rouche/argument-principle module. We instead use
its derivative mean-value bound and actual Banach contraction theorem. -/
namespace RWZ
open Set Metric Filter
open scoped Topology

noncomputable def zeroNewtonMap (f : ℂ → ℂ) (a z : ℂ) : ℂ := z-f z/a

theorem zero_newton_lipschitz {f : ℂ → ℂ} {a c : ℂ} {r : ℝ}
    (ha : a ≠ 0) (hf : ∀ z ∈ closedBall c r, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ closedBall c r, ‖deriv f z-a‖ ≤ ‖a‖/2)
    {z w : ℂ} (hz : z ∈ closedBall c r) (hw : w ∈ closedBall c r) :
    ‖zeroNewtonMap f a z-zeroNewtonMap f a w‖ ≤ (1/2:ℝ)*‖z-w‖ := by
  have hd (x : ℂ) (hx : x ∈ closedBall c r) :
      HasDerivAt (zeroNewtonMap f a) (1-deriv f x/a) x :=
    (hasDerivAt_id x).sub ((hf x hx).hasDerivAt.div_const a)
  have hn (x : ℂ) (hx : x ∈ closedBall c r) :
      ‖deriv (zeroNewtonMap f a) x‖ ≤ (1/2:ℝ) := by
    rw [(hd x hx).deriv,show (1:ℂ)-deriv f x/a = -(deriv f x-a)/a by field_simp <;> ring]
    rw [norm_div,norm_neg]
    exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr (by linarith [hb x hx])
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hn hw hz

/-- A simple zero, its explicit displacement and uniqueness are constructed
from derivative and center bounds. The desired zero is not a premise. -/
theorem zero_in_disk_of_derivative_bound {f : ℂ → ℂ} {a c : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ≠ 0)
    (hf : ∀ z ∈ closedBall c r, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ closedBall c r, ‖deriv f z-a‖ ≤ ‖a‖/2)
    (hc : ‖f c‖ ≤ r*‖a‖/2) :
    ∃ z ∈ closedBall c r, f z = 0 ∧ deriv f z ≠ 0 ∧
      ‖z-c‖ ≤ 2*‖f c‖/‖a‖ ∧
      ∀ w ∈ closedBall c r, f w = 0 → w = z := by
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hcm : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hcenter : ‖zeroNewtonMap f a c-c‖ = ‖f c‖/‖a‖ := by
    rw [zeroNewtonMap,sub_sub_cancel_left,norm_neg,norm_div]
  have hfc : ‖f c‖/‖a‖ ≤ r/2 := (div_le_iff₀ han).mpr (by linarith)
  have hmaps (z : ℂ) (hz : z ∈ closedBall c r) : zeroNewtonMap f a z ∈ closedBall c r := by
    rw [mem_closedBall,dist_eq_norm]
    calc
      _ ≤ ‖zeroNewtonMap f a z-zeroNewtonMap f a c‖+‖zeroNewtonMap f a c-c‖ := by
        simpa only [dist_eq_norm] using dist_triangle (zeroNewtonMap f a z) (zeroNewtonMap f a c) c
      _ ≤ (1/2:ℝ)*‖z-c‖+‖f c‖/‖a‖ :=
        add_le_add (zero_newton_lipschitz ha hf hb hz hcm) (le_of_eq hcenter)
      _ ≤ r := by have hzr := mem_closedBall.mp hz; rw [dist_eq_norm] at hzr; linarith
  let B := closedBall c r
  letI : Nonempty B := ⟨⟨c,hcm⟩⟩
  letI : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let T : B → B := fun z => ⟨zeroNewtonMap f a z,hmaps z z.property⟩
  have hT : ContractingWith (1/2) T := by
    refine ⟨by change (1/2:ℝ) < 1; norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (zeroNewtonMap f a z) (zeroNewtonMap f a w) ≤ (1/2:ℝ)*dist (z:ℂ) (w:ℂ)
    simp only [dist_eq_norm]
    exact zero_newton_lipschitz ha hf hb z.property w.property
  let z : B := ContractingWith.fixedPoint T hT
  have hfix : zeroNewtonMap f a (z:ℂ) = (z:ℂ) :=
    congrArg (fun t : B => (t:ℂ)) (ContractingWith.fixedPoint_isFixedPt hT)
  have hfz : f z = 0 := by
    dsimp [zeroNewtonMap] at hfix
    have hh : f z/a = 0 := by linear_combination -hfix
    exact (div_eq_zero_iff).mp hh |>.resolve_right ha
  have hsimple : deriv f z ≠ 0 := by
    intro he
    have hh := hb z z.property
    rw [he,zero_sub,norm_neg] at hh
    linarith
  have hdist : ‖(z:ℂ)-c‖ ≤ 2*‖f c‖/‖a‖ := by
    have hh := dist_triangle (zeroNewtonMap f a (z:ℂ)) (zeroNewtonMap f a c) c
    simp only [dist_eq_norm] at hh
    rw [hfix,hcenter] at hh
    have hl := zero_newton_lipschitz ha hf hb z.property hcm
    rw [hfix] at hl
    have : ‖(z:ℂ)-c‖ ≤ (1/2:ℝ)*‖(z:ℂ)-c‖+‖f c‖/‖a‖ := hh.trans (add_le_add_right hl _)
    calc
      _ ≤ 2*(‖f c‖/‖a‖) := by linarith
      _ = _ := by ring
  refine ⟨z,z.property,hfz,hsimple,hdist,?_⟩
  intro w hw hfw
  let wB : B := ⟨w,hw⟩
  have hwfix : Function.IsFixedPt T wB := by
    apply Subtype.ext
    change zeroNewtonMap f a w = w
    simp [zeroNewtonMap,hfw]
  exact congrArg (fun t : B => (t:ℂ)) (hT.fixedPoint_unique hwfix)

end RWZ
