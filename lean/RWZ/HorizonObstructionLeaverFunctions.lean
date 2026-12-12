import RWZ.HorizonObstructionLeaverGauge

namespace RWZ.HorizonObstructionLeaver
open Complex

noncomputable def coordinate (u : ℂ) : ℂ := u/(1+u)
noncomputable def gauge (N : ℕ) (u : ℂ) : ℂ := Complex.exp ((N:ℂ)*u)*(1+u)^N

noncomputable def gaugeValue (N : ℕ) (A : ℂ → ℂ) (u : ℂ) : ℂ :=
  gauge N u*A (coordinate u)
noncomputable def gaugeFirst (N : ℕ) (A Ap : ℂ → ℂ) (u : ℂ) : ℂ :=
  gauge N u*gaugeFirstReduced N u (A (coordinate u)) (Ap (coordinate u))
noncomputable def gaugeSecond (N : ℕ) (A Ap App : ℂ → ℂ) (u : ℂ) : ℂ :=
  gauge N u*gaugeSecondReduced N u (A (coordinate u)) (Ap (coordinate u)) (App (coordinate u))

private theorem one_add_hasDeriv (u : ℂ) : HasDerivAt (fun z : ℂ => 1+z) 1 u := by
  simpa using (hasDerivAt_const u (1:ℂ)).add (hasDerivAt_id u)

theorem coordinate_hasDeriv {u : ℂ} (hu : 1+u≠0) :
    HasDerivAt coordinate (1/(1+u)^2) u := by
  apply ((hasDerivAt_id u).div (one_add_hasDeriv u) hu).congr_deriv
  field_simp (disch := simp [hu]) [hu]

theorem gauge_hasDeriv (N : ℕ) {u : ℂ} (hu : 1+u≠0) :
    HasDerivAt (gauge N) (gauge N u*gaugeLogFirst N u) u := by
  have he := (Complex.hasDerivAt_exp ((N:ℂ)*u)).comp u ((hasDerivAt_id u).const_mul (N:ℂ))
  have hd := he.mul ((one_add_hasDeriv u).pow N)
  apply hd.congr_deriv
  unfold gauge gaugeLogFirst
  cases N with
  | zero => simp
  | succ n =>
    push_cast
    field_simp (disch := simp [hu]) [hu,pow_succ]
    ring

private theorem logFirst_hasDeriv (N : ℕ) {u : ℂ} (hu : 1+u≠0) :
    HasDerivAt (gaugeLogFirst N) (-((N:ℂ)/(1+u)^2)) u := by
  have hd := (((hasDerivAt_id u).add_const 2).const_mul (N:ℂ)).div (one_add_hasDeriv u) hu
  apply hd.congr_deriv
  field_simp (disch := simp [hu]) [hu]
  ring

private theorem coordinateFirst_hasDeriv {u : ℂ} (hu : 1+u≠0) :
    HasDerivAt (fun z : ℂ => 1/(1+z)^2) (-2/(1+u)^3) u := by
  have hd := (hasDerivAt_const u (1:ℂ)).div ((one_add_hasDeriv u).pow 2) (pow_ne_zero 2 hu)
  apply hd.congr_deriv
  field_simp (disch := simp [hu]) [hu]
  ring

theorem gaugeValue_hasDeriv (N : ℕ) {A Ap : ℂ → ℂ} {u : ℂ} (hu : 1+u≠0)
    (hA : HasDerivAt A (Ap (coordinate u)) (coordinate u)) :
    HasDerivAt (gaugeValue N A) (gaugeFirst N A Ap u) u := by
  have hd := (gauge_hasDeriv N hu).mul (hA.comp u (coordinate_hasDeriv hu))
  apply hd.congr_deriv
  unfold gaugeFirst gaugeFirstReduced
  simp only [Function.comp_apply]
  ring

theorem gaugeFirst_hasDeriv (N : ℕ) {A Ap App : ℂ → ℂ} {u : ℂ} (hu : 1+u≠0)
    (hA : HasDerivAt A (Ap (coordinate u)) (coordinate u))
    (hAp : HasDerivAt Ap (App (coordinate u)) (coordinate u)) :
    HasDerivAt (gaugeFirst N A Ap) (gaugeSecond N A Ap App u) u := by
  have hy := hA.comp u (coordinate_hasDeriv hu)
  have hj := hAp.comp u (coordinate_hasDeriv hu)
  have hd := (gauge_hasDeriv N hu).mul
    (((logFirst_hasDeriv N hu).mul hy).add ((coordinateFirst_hasDeriv hu).mul hj))
  convert hd using 1
  · funext y
    unfold gaugeFirst gaugeFirstReduced
    simp only [Function.comp_apply,div_eq_mul_inv]
    ring
  · unfold gaugeSecond gaugeSecondReduced
    simp only [Function.comp_apply]
    field_simp (disch := simp [hu]) [hu]
    ring

/-- Genuine zero-frequency radial operator transformation after inserting
both explicitly differentiated gauge rows. -/
theorem actual_gauge_operator (L : ℝ) (N : ℕ) (A Ap App : ℂ → ℂ)
    (u : ℂ) (hu : 1+u≠0) :
    clearedEnvelope L N u (gaugeValue N A u) (gaugeFirst N A Ap u)
      (gaugeSecond N A Ap App u)=gauge N u*(1+u)*
        leaverOperator L N (coordinate u) (A (coordinate u)) (Ap (coordinate u)) (App (coordinate u)) := by
  calc
    _ = gauge N u*clearedEnvelope L N u (A (coordinate u))
        (gaugeFirstReduced N u (A (coordinate u)) (Ap (coordinate u)))
        (gaugeSecondReduced N u (A (coordinate u)) (Ap (coordinate u)) (App (coordinate u))) := by
      unfold clearedEnvelope gaugeValue gaugeFirst gaugeSecond
      ring
    _ = _ := by rw [actual_RW_Leaver_operator_identity L N u _ _ _ hu];unfold coordinate;ring

theorem gaugeValue_zero (N : ℕ) (A : ℂ → ℂ) : gaugeValue N A 0=A 0 := by
  simp [gaugeValue,gauge,coordinate]

end RWZ.HorizonObstructionLeaver
