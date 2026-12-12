import RWZ.HorizonObstructionLeaverRecurrence
import RWZ.LambertPhysical

namespace RWZ.HorizonObstructionLeaver
open Complex

/-- Actual RW envelope residual after H=e^(-NX/2)F(rho-1). -/
noncomputable def rwEnvelopeResidual (L : ℝ) (N : ℕ) (u F0 F1 F2 : ℂ) : ℂ :=
  u^2/(1+u)^2*F2+(u/(1+u)^3-(N:ℂ)*u/(1+u))*F1-
    complexRWPotential L (1+u)*F0

noncomputable def clearedEnvelope (L : ℝ) (N : ℕ) (u F0 F1 F2 : ℂ) : ℂ :=
  u*(1+u)^2*F2+((1+u)-(N:ℂ)*(1+u)^3)*F1-((L:ℂ)*(1+u)-3)*F0

theorem actual_RW_potential_clearing (L : ℝ) (N : ℕ) (u F0 F1 F2 : ℂ)
    (hu : u≠0) (hp : 1+u≠0) :
    clearedEnvelope L N u F0 F1 F2=(1+u)^4/u*rwEnvelopeResidual L N u F0 F1 F2 := by
  unfold clearedEnvelope rwEnvelopeResidual complexRWPotential
  generalize hr : 1+u=r at hp ⊢
  have hru : r-1=u := by linear_combination -hr
  rw [hru]
  field_simp (disch := simp [hu,hp]) [hu,hp]
  ring

noncomputable def gaugeLogFirst (N : ℕ) (u : ℂ) : ℂ := (N:ℂ)*(u+2)/(1+u)

noncomputable def gaugeFirstReduced (N : ℕ) (u A0 A1 : ℂ) : ℂ :=
  gaugeLogFirst N u*A0+A1/(1+u)^2

noncomputable def gaugeSecondReduced (N : ℕ) (u A0 A1 A2 : ℂ) : ℂ :=
  (gaugeLogFirst N u^2-(N:ℂ)/(1+u)^2)*A0+
    (2*gaugeLogFirst N u/(1+u)^2-2/(1+u)^3)*A1+A2/(1+u)^4

noncomputable def leaverOperator (L : ℝ) (N : ℕ) (v A0 A1 A2 : ℂ) : ℂ :=
  v*(1-v)^2*A2+
    ((1-(N:ℂ))+(4*(N:ℂ)-4)*v+(3-2*(N:ℂ))*v^2)*A1+
    (-2*(N:ℂ)^2+2*(N:ℂ)-(L:ℂ)+3+((N:ℂ)^2-2*(N:ℂ)-3)*v)*A0

/-- Exact radial gauge/coordinate identity for the ACTUAL cleared RW
operator. Function/derivative inputs are still explicit; the actual
Taylor/Frobenius identification is a subsequent obligation. -/
theorem actual_RW_Leaver_operator_identity (L : ℝ) (N : ℕ)
    (u A0 A1 A2 : ℂ) (hp : 1+u≠0) :
    clearedEnvelope L N u A0 (gaugeFirstReduced N u A0 A1)
      (gaugeSecondReduced N u A0 A1 A2)=
        (1+u)*leaverOperator L N (u/(1+u)) A0 A1 A2 := by
  unfold clearedEnvelope gaugeFirstReduced gaugeSecondReduced gaugeLogFirst leaverOperator
  generalize hr : 1+u=r at hp ⊢
  have hur : u=r-1 := by linear_combination hr
  rw [hur]
  field_simp (disch := simp [hp]) [hp]
  ring

end RWZ.HorizonObstructionLeaver
