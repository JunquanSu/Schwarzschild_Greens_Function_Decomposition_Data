import RWZ.PhysicalBesselFirstVariationRemainder

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual regular-origin recurrence for f=rho^3 g. Negative-index terms
are explicitly absent, not totalized as copies of a0. -/
noncomputable def originRegularCoeff (L : ℝ) (ν : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (((2:ℂ)*(n:ℂ)^2+9*(n:ℂ)+6-(L:ℂ))*originRegularCoeff L ν n-
      (if 1 ≤ n then (((n:ℂ)+1)*((n:ℂ)+2)-(L:ℂ))*originRegularCoeff L ν (n-1) else 0)+
      (if 3 ≤ n then ν^2*originRegularCoeff L ν (n-3) else 0))/
        (((n:ℂ)+1)*((n:ℂ)+5))
termination_by n => n
decreasing_by all_goals omega

theorem origin_regular_coeff_zero (L : ℝ) (ν : ℂ) : originRegularCoeff L ν 0 = 1 := by
  rw [originRegularCoeff]

theorem origin_regular_coeff_step (L : ℝ) (ν : ℂ) (n : ℕ) :
    originRegularCoeff L ν (n+1) =
      (((2:ℂ)*(n:ℂ)^2+9*(n:ℂ)+6-(L:ℂ))*originRegularCoeff L ν n-
        (if 1 ≤ n then (((n:ℂ)+1)*((n:ℂ)+2)-(L:ℂ))*originRegularCoeff L ν (n-1) else 0)+
        (if 3 ≤ n then ν^2*originRegularCoeff L ν (n-3) else 0))/
          (((n:ℂ)+1)*((n:ℂ)+5)) := by rw [originRegularCoeff]

noncomputable def originRWClearedResidual (L : ℝ) (ν ρ f f1 f2 : ℂ) : ℂ :=
  ρ^2*(ρ-1)^2*f2+ρ*(ρ-1)*f1-(ν^2*ρ^4+(ρ-1)*((L:ℂ)*ρ-3))*f

noncomputable def originRegularResidual (L : ℝ) (ν ρ g g1 g2 : ℂ) : ℂ :=
  ρ*(ρ-1)^2*g2+(ρ-1)*(6*ρ-5)*g1+((6-(L:ℂ))*(ρ-1)-ν^2*ρ^3)*g

theorem origin_regular_residual_identity (L : ℝ) (ν ρ g g1 g2 : ℂ) :
    originRWClearedResidual L ν ρ (ρ^3*g) (3*ρ^2*g+ρ^3*g1)
      (6*ρ*g+6*ρ^2*g1+ρ^3*g2) = ρ^4*originRegularResidual L ν ρ g g1 g2 := by
  unfold originRWClearedResidual originRegularResidual
  ring

theorem origin_regular_coeff_one (L : ℝ) (ν : ℂ) :
    originRegularCoeff L ν 1 = (6-(L:ℂ))/5 := by
  norm_num [originRegularCoeff]

theorem origin_regular_coeff_two (L : ℝ) (ν : ℂ) :
    originRegularCoeff L ν 2 = (6-(L:ℂ))*(12-(L:ℂ))/60 := by
  norm_num [originRegularCoeff]
  ring

theorem origin_regular_coeff_three (L : ℝ) (ν : ℂ) :
    originRegularCoeff L ν 3 = (6-(L:ℂ))*(12-(L:ℂ))*(20-(L:ℂ))/1260 := by
  norm_num [originRegularCoeff]
  ring

theorem origin_regular_coeff_four (L : ℝ) (ν : ℂ) :
    originRegularCoeff L ν 4 =
      (6-(L:ℂ))*(12-(L:ℂ))*(20-(L:ℂ))*(30-(L:ℂ))/40320+ν^2/32 := by
  norm_num [originRegularCoeff]
  ring

end RWZ
