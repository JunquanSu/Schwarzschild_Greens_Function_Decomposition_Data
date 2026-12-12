import RWZ.HorizonModelGauge

namespace RWZ
open PowerSeries

noncomputable def modelTheta (F : PowerSeries ℝ) : PowerSeries ℝ := X*derivative ℝ F
noncomputable def modelEuler (N : ℕ) (F : PowerSeries ℝ) : PowerSeries ℝ :=
  modelTheta (modelTheta F)-C ℝ (N:ℝ)*modelTheta F

theorem model_theta_coeff (F : PowerSeries ℝ) (m : ℕ) :
    coeff ℝ m (modelTheta F) = (m:ℝ)*coeff ℝ m F := by
  cases m with
  | zero => simp [modelTheta,coeff_zero_X_mul]
  | succ n =>
    unfold modelTheta
    have hx : coeff ℝ (n+1) (X*derivative ℝ F) = coeff ℝ n (derivative ℝ F) := by
      simpa only [pow_one] using coeff_X_pow_mul (derivative ℝ F) 1 n
    rw [hx,coeff_derivative]
    push_cast
    ring

theorem model_euler_coeff (N m : ℕ) (F : PowerSeries ℝ) :
    coeff ℝ m (modelEuler N F) = (m:ℝ)*((m:ℝ)-(N:ℝ))*coeff ℝ m F := by
  simp only [modelEuler,map_sub,model_theta_coeff,coeff_C_mul]
  ring

theorem model_hyper_euler (N : ℕ) (β : ℝ) (F : PowerSeries ℝ) :
    modelHyperOperator N β F = (1-X)*modelEuler N F-
      C ℝ (2*β)*X*modelTheta F-C ℝ (β*(β-(N:ℝ)))*X*F := by
  unfold modelHyperOperator modelEuler modelTheta
  simp only [Derivation.leibniz,derivative_X,smul_eq_mul,mul_one,map_mul,map_ofNat,
    map_sub,map_add,map_one]
  ring

/-- Exact coefficient equation of the gauged model, including the resonant
index. This is coefficient algebra, not an assumed hypergeometric ODE. -/
theorem model_hyper_coeff (N n : ℕ) (β : ℝ) (F : PowerSeries ℝ) :
    coeff ℝ (n+1) (modelHyperOperator N β F) =
      ((n:ℝ)+1)*((n:ℝ)+1-(N:ℝ))*coeff ℝ (n+1) F-
        (β+(n:ℝ))*(β-(N:ℝ)+(n:ℝ))*coeff ℝ n F := by
  have hx (P : PowerSeries ℝ) : coeff ℝ (n+1) (X*P) = coeff ℝ n P := by
    simpa only [pow_one] using coeff_X_pow_mul P 1 n
  rw [model_hyper_euler]
  simp only [sub_mul,one_mul,map_sub]
  rw [hx]
  have hc (a : ℝ) (P : PowerSeries ℝ) : coeff ℝ (n+1) (C ℝ a*X*P) = a*coeff ℝ n P := by
    rw [mul_assoc,coeff_C_mul,hx]
  rw [hc,hc,model_euler_coeff,model_euler_coeff,model_theta_coeff]
  push_cast
  ring

noncomputable def modelHyperCoeff (N : ℕ) (β : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((β+(n:ℝ))*(β-(N:ℝ)+(n:ℝ)))/
      (((n:ℝ)+1)*((n:ℝ)+1-(N:ℝ)))*modelHyperCoeff N β n

noncomputable def modelHyperSeries (N : ℕ) (β : ℝ) : PowerSeries ℝ := mk (modelHyperCoeff N β)

theorem model_hyper_low_coeff (N : ℕ) (β : ℝ) (m : ℕ) (hm : m < N) :
    coeff ℝ m (modelHyperOperator N β (modelHyperSeries N β)) = 0 := by
  cases m with
  | zero =>
    rw [model_hyper_euler]
    simp [modelEuler,modelTheta]
  | succ n =>
    rw [model_hyper_coeff]
    simp only [modelHyperSeries,coeff_mk,modelHyperCoeff]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hN : (n:ℝ)+1-(N:ℝ) ≠ 0 := by
      have hh : (n:ℝ)+1 < (N:ℝ) := by exact_mod_cast hm
      linarith
    field_simp
    <;> ring

theorem model_hyper_resonant_coeff (n : ℕ) (β : ℝ) :
    coeff ℝ (n+1) (modelHyperOperator (n+1) β (modelHyperSeries (n+1) β)) =
      -(β+(n:ℝ))*(β-1)*modelHyperCoeff (n+1) β n := by
  rw [model_hyper_coeff]
  simp only [modelHyperSeries,coeff_mk]
  push_cast
  ring
end RWZ
