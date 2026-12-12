import RWZ.HorizonExteriorBridgeCanonical
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Identity principle with an actual real accumulation set. No endpoint
or desired state equality is supplied to the physical consumers below. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_bridge_real_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set ℂ} {f g : ℂ → E} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hU : IsPreconnected U) {a : ℝ} (ha : (a:ℂ)∈U)
    {r : ℝ} (hr : 0<r) (he : ∀ x : ℝ, |x-a|<r → f (x:ℂ)=g (x:ℂ)) : EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg hU ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := min r ε/2
  have hd : 0<d := by dsimp [d]; positivity
  have hdr : d<r := by dsimp [d]; have h := min_le_left r ε; linarith
  have hde : d<ε := by dsimp [d]; have h := min_le_right r ε; linarith
  refine ⟨((a+d:ℝ):ℂ),⟨he _ (by simpa [abs_of_pos hd] using hdr),?_⟩,?_⟩
  · simp only [mem_singleton_iff]
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith
  · rw [dist_comm,dist_eq_norm]
    have heq : ((a+d:ℝ):ℂ)-(a:ℂ)=(d:ℂ) := by push_cast; ring
    simpa only [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] using hde

def horizonExteriorBridgeLeftDomain : Set ℂ := horizonExteriorStateStrip∩{X | X.re<0}
def horizonExteriorBridgeRightDomain : Set ℂ := horizonExteriorStateStrip∩exteriorRightHalfPlane

theorem horizon_exterior_bridge_left_domain_open : IsOpen horizonExteriorBridgeLeftDomain :=
  horizon_exterior_state_strip_open.inter (isOpen_lt Complex.continuous_re continuous_const)

theorem horizon_exterior_bridge_right_domain_open : IsOpen horizonExteriorBridgeRightDomain :=
  horizon_exterior_state_strip_open.inter exterior_right_halfplane_open

theorem horizon_exterior_bridge_left_domain_convex : Convex ℝ horizonExteriorBridgeLeftDomain :=
  horizon_exterior_bridge_strip_convex.inter (convex_halfSpace_re_lt 0)

theorem horizon_exterior_bridge_right_domain_convex : Convex ℝ horizonExteriorBridgeRightDomain :=
  horizon_exterior_bridge_strip_convex.inter (convex_halfSpace_re_gt 0)

theorem horizon_exterior_bridge_canonical_rows (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (x : ℝ) :
    horizonExteriorBridgeState p ell hell s (x:ℂ)=
      (canonicalHorizon (horizonArcExpansion p ell hell) s x,
       deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) x) := by
  rw [horizon_exterior_bridge_state_real]
  apply Prod.ext
  · rfl
  · exact (continued_horizon_derivative (horizonArcExpansion p ell hell).continuous
      (horizonArcExpansion p ell hell).w (horizonExpansionAnchor (horizonArcExpansion p ell hell)) s x).deriv.symm

end RWZ
