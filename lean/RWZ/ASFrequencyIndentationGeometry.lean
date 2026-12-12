import RWZ.Arc
import RWZ.ExteriorJostParameter

namespace RWZ.ASFrequencyIndentation
open Complex Real Set Filter ExteriorJost
open scoped Topology

noncomputable def radial (σ r θ : ℝ) : ℂ :=
  (r:ℂ)*Complex.exp (-((σ:ℂ)*Complex.I)*(θ:ℂ))

noncomputable def point (a : ℂ) (σ r θ : ℝ) : ℂ := a+radial σ r θ

noncomputable def tangent (σ r θ : ℝ) : ℂ :=
  -((σ:ℂ)*Complex.I)*radial σ r θ

theorem radial_norm (σ r θ : ℝ) : ‖radial σ r θ‖=|r| := by
  simp [radial,norm_mul,Complex.norm_exp,Complex.mul_re]

theorem point_distance (a : ℂ) (σ r θ : ℝ) : dist (point a σ r θ) a=|r| := by
  simp [point,dist_eq_norm,radial_norm]

theorem radial_ne_zero (σ θ : ℝ) {r : ℝ} (hr : r ≠ 0) : radial σ r θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)

theorem point_hasDerivAt (a : ℂ) (σ r θ : ℝ) :
    HasDerivAt (point a σ r) (tangent σ r θ) θ := by
  have h0 := (hasDerivAt_id θ).ofReal_comp
  have h1 := (h0.const_mul (-((σ:ℂ)*Complex.I))).cexp
  have h := (h1.const_mul (r:ℂ)).const_add a
  convert h using 1
  dsimp [point,radial,tangent]
  ring

/-- The interior of the bank-sigma half-arc lies in the genuine strict
frequency bank; the two real endpoints require only AE treatment. -/
theorem point_in_bank {a : ℂ} (ha : a.im=0) {σ r θ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hr : 0<r) (hθ : θ ∈ Ioo 0 Real.pi) :
    point a σ r θ ∈ rayDampingDomain σ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rcases hσ with rfl|rfl <;>
    simp [point,radial,rayDampingDomain,damping,speed,Complex.mul_re,
      Complex.mul_im,Complex.exp_im,ha] <;> nlinarith [mul_pos hr hs]

theorem tangent_multiplier_norm {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ‖-((σ:ℂ)*Complex.I)‖=1 := by
  rcases hσ with rfl|rfl <;> simp

end RWZ.ASFrequencyIndentation
