import RWZ.OriginRadialLogPrimitive
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace RWZ.OriginRadialLog
open Set Filter Complex Finset
open scoped Topology

noncomputable def laurentPrimitive (L : ℝ) (ν r : ℂ) : ℂ :=
  miracleJet (regularizer L ν) 0/(-4)*r^(-4:ℤ)+
  miracleJet (regularizer L ν) 1/(-3)*r^(-3:ℤ)+
  miracleJet (regularizer L ν) 2/(-2)*r^(-2:ℤ)+
  miracleJet (regularizer L ν) 3/(-1)*r^(-1:ℤ)

private theorem power_primitive_derivative (d r : ℂ) (n : ℤ) (hn : (n:ℂ)≠0) (hr : r≠0) :
    HasDerivAt (fun z : ℂ=>d/(n:ℂ)*z^n) (d*r^(n-1)) r := by
  have h := (hasDerivAt_zpow n r (Or.inl hr)).const_mul (d/(n:ℂ))
  apply h.congr_deriv
  rw [←mul_assoc,div_mul_cancel₀ _ hn]

theorem laurent_primitive_hasDeriv (L : ℝ) (ν : ℂ) {r : ℂ} (hr : r≠0) :
    HasDerivAt (laurentPrimitive L ν)
      (miracleJet (regularizer L ν) 0/r^5+miracleJet (regularizer L ν) 1/r^4+
        miracleJet (regularizer L ν) 2/r^3+miracleJet (regularizer L ν) 3/r^2) r := by
  have h0 := power_primitive_derivative (miracleJet (regularizer L ν) 0) r (-4) (by norm_num) hr
  have h1 := power_primitive_derivative (miracleJet (regularizer L ν) 1) r (-3) (by norm_num) hr
  have h2 := power_primitive_derivative (miracleJet (regularizer L ν) 2) r (-2) (by norm_num) hr
  have h3 := power_primitive_derivative (miracleJet (regularizer L ν) 3) r (-1) (by norm_num) hr
  unfold laurentPrimitive
  simpa [zpow_neg,zpow_ofNat,div_eq_mul_inv] using ((h0.add h1).add h2).add h3

theorem actual_integrand_division (L : ℝ) (ν : ℂ) {r : ℂ} (hr : r≠0) :
    miracleJet (regularizer L ν) 0/r^5+miracleJet (regularizer L ν) 1/r^4+
      miracleJet (regularizer L ν) 2/r^3+miracleJet (regularizer L ν) 3/r^2+
      miracleJet (regularizer L ν) 4/r+tail L ν 5 r=regularizer L ν r/r^5 := by
  rw [actual_finite_division L ν 5 r]
  norm_num [Finset.sum_range_succ]
  field_simp (disch := simp [hr]) [hr]
  ring

noncomputable def logarithmicPrimitive (L : ℝ) (ν : ℂ) (logBranch : ℂ→ℂ) (r : ℂ) : ℂ :=
  laurentPrimitive L ν r+miracleJet (regularizer L ν) 4*logBranch r+primitive L ν r

theorem logarithmic_primitive_hasDeriv (L : ℝ) (ν : ℂ) {logBranch : ℂ→ℂ} {r : ℂ}
    (hr : r≠0) (hp : HasDerivAt (primitive L ν) (tail L ν 5 r) r)
    (hl : HasDerivAt logBranch r⁻¹ r) :
    HasDerivAt (logarithmicPrimitive L ν logBranch) (regularizer L ν r/r^5) r := by
  have h := ((laurent_primitive_hasDeriv L ν hr).add (hl.const_mul (miracleJet (regularizer L ν) 4))).add hp
  apply h.congr_deriv
  simpa only [div_eq_mul_inv] using actual_integrand_division L ν hr

end RWZ.OriginRadialLog
