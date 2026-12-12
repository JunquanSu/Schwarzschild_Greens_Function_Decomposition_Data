import RWZ.Jordan

/-! Physical coefficient identities and positivity. These do not construct Jost solutions. -/
namespace RWZ
open Real intervalIntegral

/-- Dimensionless axial potential, z=2M/r and L=ell(ell+1). -/
noncomputable def rwPotential (L z : ℝ) : ℝ := (1-z)*z^2*(L-3*z)

/-- Dimensionless polar potential, lambda=(L-2)/2. -/
noncomputable def zerilliPotential (lam z : ℝ) : ℝ :=
  (1-z)*z^2*(8*lam^2*(lam+1)+12*lam^2*z+18*lam*z^2+9*z^3)/(2*lam+3*z)^2

theorem rw_positive {L z : ℝ} (hL : 6 ≤ L) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < rwPotential L z := by
  unfold rwPotential
  apply mul_pos (mul_pos (by linarith) (sq_pos_of_pos hz0))
  linarith

theorem zerilli_positive {lam z : ℝ} (hlam : 2 ≤ lam) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < zerilliPotential lam z := by
  unfold zerilliPotential
  have hlam0 : 0 < lam := by linarith
  have h1 : 0 < 1-z := by linarith
  positivity

/-- Tortoise Jacobian cancellation on the exterior; no implicit variable change. -/
theorem rw_jacobian (L z : ℝ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    rwPotential L z / (z^2*(1-z)) = L-3*z := by
  unfold rwPotential
  have hz : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  field_simp [hz0, hz]
  ring

/-- The exact transformed mass integral is L-3/2; the tortoise substitution
and full-line L1 resolvent estimate remain separate obligations. -/
theorem rw_transformed_mass (L : ℝ) :
    (∫ z in (0:ℝ)..(1:ℝ), (L-3*z)) = L-3/2 := by
  rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const,
    integral_const_mul, integral_id]
  norm_num
end RWZ
