import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import RWZ.HorizonObstruction

/-! Exact formal gauge step of H8 (11). These are formal coefficient
identities; no convergence or physical Lambert coefficient bound is inferred. -/
namespace RWZ
open PowerSeries

noncomputable def modelGaugeCoeff (β : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((n:ℝ)-β)/((n:ℝ)+1)*modelGaugeCoeff β n

noncomputable def modelGauge (β : ℝ) : PowerSeries ℝ := mk (modelGaugeCoeff β)

theorem model_gauge_unit (β : ℝ) : coeff ℝ 0 (modelGauge β) = 1 := by
  simp [modelGauge,modelGaugeCoeff]

/-- Exact first-order identity of the binomial prefactor (1-z)^beta,
proved from its recursively printed coefficients. -/
theorem model_gauge_first (β : ℝ) :
    (1-X)*derivative ℝ (modelGauge β) = -(C ℝ β)*modelGauge β := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,coeff_derivative]
    simp [modelGauge,modelGaugeCoeff,coeff_C_mul]
  | succ n =>
    have hx : coeff ℝ (n+1) (X*derivative ℝ (modelGauge β)) =
        coeff ℝ n (derivative ℝ (modelGauge β)) := by
      simpa only [pow_one] using coeff_X_pow_mul (derivative ℝ (modelGauge β)) 1 n
    simp only [sub_mul,one_mul,map_sub,neg_mul,map_neg,coeff_C_mul]
    rw [hx,coeff_derivative,coeff_derivative]
    simp only [modelGauge,coeff_mk,modelGaugeCoeff]
    push_cast
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hn' : (n:ℝ)+1+1 ≠ 0 := by positivity
    field_simp
    <;> ring

theorem model_gauge_second (β : ℝ) :
    (1-X)^2*derivative ℝ (derivative ℝ (modelGauge β)) =
      C ℝ (β*(β-1))*modelGauge β := by
  have hd := congrArg (derivative ℝ) (model_gauge_first β)
  simp only [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,derivative_X,map_neg,
    derivative_C,smul_eq_mul,sub_zero,zero_sub,neg_zero,mul_zero,add_zero] at hd
  have hl : (1-X)*derivative ℝ (derivative ℝ (modelGauge β)) =
      (1-C ℝ β)*derivative ℝ (modelGauge β) := by
    calc
      _ = ((1-X)*derivative ℝ (derivative ℝ (modelGauge β))+
        derivative ℝ (modelGauge β)*(-1))+derivative ℝ (modelGauge β) := by ring
      _ = _ := by rw [hd]; ring
  calc
    _ = (1-X)*((1-X)*derivative ℝ (derivative ℝ (modelGauge β))) := by ring
    _ = (1-X)*((1-C ℝ β)*derivative ℝ (modelGauge β)) := by rw [hl]
    _ = (1-C ℝ β)*((1-X)*derivative ℝ (modelGauge β)) := by ring
    _ = (1-C ℝ β)*(-(C ℝ β)*modelGauge β) := by rw [model_gauge_first]
    _ = _ := by simp only [map_mul,map_sub,map_one]; ring

noncomputable def modelRadialOperator (N : ℕ) (α : ℝ) (B : PowerSeries ℝ) : PowerSeries ℝ :=
  X^2*(1-X)^2*derivative ℝ (derivative ℝ B)+
    C ℝ (1-(N:ℝ))*X*(1-X)^2*derivative ℝ B-C ℝ α*X*B

noncomputable def modelHyperOperator (N : ℕ) (β : ℝ) (F : PowerSeries ℝ) : PowerSeries ℝ :=
  X^2*(1-X)*derivative ℝ (derivative ℝ F)+
    X*(C ℝ (1-(N:ℝ))-C ℝ (1-(N:ℝ)+2*β)*X)*derivative ℝ F-
    C ℝ (β*(β-(N:ℝ)))*X*F

/-- Exact hypergeometric gauge identity of H8 (11), as a formal series
operator identity. The prefactor and both derivative identities are proved. -/
theorem model_gauge_operator (N : ℕ) (β : ℝ) (F : PowerSeries ℝ) :
    modelRadialOperator N (β*(β-1)) (modelGauge β*F) =
      modelGauge β*(1-X)*modelHyperOperator N β F := by
  have h1 := model_gauge_first β
  have h2 := model_gauge_second β
  unfold modelRadialOperator modelHyperOperator
  simp only [Derivation.leibniz,map_add,smul_eq_mul]
  calc
    _ = X^2*F*((1-X)^2*derivative ℝ (derivative ℝ (modelGauge β)))+
        (2*X^2*(1-X)*derivative ℝ F+C ℝ (1-(N:ℝ))*X*(1-X)*F)*
          ((1-X)*derivative ℝ (modelGauge β))+
        X^2*(1-X)^2*modelGauge β*derivative ℝ (derivative ℝ F)+
        C ℝ (1-(N:ℝ))*X*(1-X)^2*modelGauge β*derivative ℝ F-
        C ℝ (β*(β-1))*X*modelGauge β*F := by ring
    _ = _ := by rw [h1,h2]; simp only [map_mul,map_sub,map_add,map_one,map_ofNat,map_natCast]; ring
end RWZ
