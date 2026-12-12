import RWZ.CutStrengthReality
import RWZ.PhysicalUpperKernel
import Mathlib.Analysis.Analytic.Uniqueness

namespace RWZ
open Set Filter Complex ExteriorJost
open scoped Topology
set_option maxHeartbeats 1800000

theorem exterior_parity_domain_preconnected (σ : ℝ) : IsPreconnected (rayDampingDomain σ) := by
  let f : ℂ →ₗ[ℝ] ℝ := (-σ) • Complex.imCLM.toLinearMap
  have he : rayDampingDomain σ = f ⁻¹' Ioi 0 := by
    ext s
    simp [f,rayDampingDomain,damping,speed,Complex.mul_re]
    ring_nf
  rw [he]
  exact ((convex_Ioi (0:ℝ)).linear_preimage f).isPreconnected

theorem exterior_parity_strict_factor {σ : ℝ} {s : ℂ} (hd : 0 < (damping s σ).re) (γ : ℝ) :
    (γ:ℂ)-s ≠ 0 := by
  intro he
  have hs : s = (γ:ℂ) := (sub_eq_zero.mp he).symm
  simp [hs,damping,speed,Complex.mul_re] at hd

/-- The strict bank is one connected halfplane, and the actual UHP overlap
contains a neighborhood of 1-i*sigma. This identity theorem supplies whole-
bank continuation without postulating a continued parity conclusion. -/
theorem exterior_parity_identity {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (rayDampingDomain σ)) (hg : AnalyticOnNhd ℂ g (rayDampingDomain σ))
    (hoverlap : ∀ s ∈ rayDampingDomain σ, 0 < s.re → f s = g s) :
    EqOn f g (rayDampingDomain σ) := by
  let a : ℂ := 1-speed σ
  have ha : a ∈ rayDampingDomain σ := by
    rcases hσ with rfl|rfl <;> norm_num [a,rayDampingDomain,damping,speed]
  have har : 0 < a.re := by simp [a,speed,Complex.mul_re]
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (exterior_parity_domain_preconnected σ) ha
  filter_upwards [(ray_damping_domain_open σ).mem_nhds ha,
    Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds har)] with s hs hr
  exact hoverlap s hs hr

end RWZ
