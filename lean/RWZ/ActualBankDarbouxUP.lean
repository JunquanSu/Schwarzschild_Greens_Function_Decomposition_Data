import RWZ.ActualBankDarboux

namespace RWZ.ActualBankDarboux
open Set Filter Complex ExteriorJost GreenKernel
open scoped Topology
set_option maxHeartbeats 1800000

/-- Actual RW spatial ODE evaluates the derivative of D UP. -/
theorem up_darboux_derivative (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (darbouxWave (physicalDarbouxU (multipoleL ell)) (ContinuedUP.value .axial ell σ s))
      ((physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        ContinuedUP.value .axial ell σ s X+
        physicalDarbouxU (multipoleL ell) X*deriv (ContinuedUP.value .axial ell σ s) X) X := by
  have h := physical_darboux_classical_first (multipole_L_bound ell hell) s
    (ContinuedUP.classical .axial ell hell σ s) X
  change HasDerivAt _ ((physicalDarbouxU (multipoleL ell) X^2-
    (darbouxGamma (multipoleL ell):ℂ)^2-(I*s)^2)*ContinuedUP.value .axial ell σ s X+
    physicalDarbouxU (multipoleL ell) X*deriv (ContinuedUP.value .axial ell σ s) X) X at h
  convert h using 1 <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Frozen actual exterior UP seed, both spatial rows, at the actual anchor. -/
theorem up_anchor (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.value .polar ell σ s 1 =
      ContinuedUP.first .axial ell σ s 1+
        physicalDarbouxU (multipoleL ell) 1*ContinuedUP.value .axial ell σ s 1 ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.first .polar ell σ s 1 =
      (physicalDarbouxU (multipoleL ell) 1^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        ContinuedUP.value .axial ell σ s 1+
        physicalDarbouxU (multipoleL ell) 1*ContinuedUP.first .axial ell σ s 1 := by
  have hs := (guards hd 0).1
  have hr := ContinuedUP.state_eq_spatial .axial ell hell hσ hs hd.le (by norm_num : (0:ℝ)<1)
  have hz := ContinuedUP.state_eq_spatial .polar ell hell hσ hs hd.le (by norm_num : (0:ℝ)<1)
  have he := exterior_parity_closed_state ell hell hσ (by norm_num : (0:ℝ)<1) hs hd.le
  change _ = (_,_) at hr hz
  change _ ∧ _
  dsimp only [ContinuedUP.value,ContinuedUP.first]
  rw [hr,hz]
  exact he

/-- The ordinary actual global-UP equality from the frozen seed and actual
Zerilli ODE uniqueness. No boundary connection/parity premise is supplied. -/
theorem up_normalized (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    (fun X => darbouxWave (physicalDarbouxU (multipoleL ell))
      (ContinuedUP.value .axial ell σ s) X/((darbouxGamma (multipoleL ell):ℂ)-s)) =
      ContinuedUP.value .polar ell σ s := by
  let L := multipoleL ell
  let γ : ℂ := darbouxGamma L
  let H := ContinuedUP.classical .axial ell hell σ s
  let Z := ContinuedUP.classical .polar ell hell σ s
  let F := fun X => darbouxWave (physicalDarbouxU L) H.value X/(γ-s)
  have hL := multipole_L_bound ell hell
  have hn : γ-s ≠ 0 := (guards hd _).2.2
  have hD (X : ℝ) := physical_darboux_classical_first hL s H X
  have hFd (X : ℝ) : HasDerivAt F (deriv F X) X :=
    ((hD X).div_const (γ-s)).differentiableAt.hasDerivAt
  have hFe : deriv F = fun X => deriv (darbouxWave (physicalDarbouxU L) H.value) X/(γ-s) := by
    funext X; exact ((hD X).differentiableAt.hasDerivAt.div_const (γ-s)).deriv
  have hFdd (X : ℝ) : HasDerivAt (deriv F)
      ((s^2+(physicalZerilli ((L-2)/2) X:ℂ))*F X) X := by
    rw [hFe]
    have h := (physical_darboux_wave_equation hL (Complex.I*s) H.value H.hasDeriv_value
      (fun x => by
        have hx := H.hasDeriv_first x
        change HasDerivAt (deriv H.value) ((s^2+(physicalRW L x:ℂ))*H.value x) x at hx
        convert hx using 1
        change ((physicalRW L x:ℂ)-(Complex.I*s)^2)*H.value x = _
        ring_nf; simp [Complex.I_sq]) X).div_const (γ-s)
    convert h using 1 <;> dsimp [F,γ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have he := up_anchor ell hell hσ hd
  have hv : F 1 = Z.value 1 := by
    apply (div_eq_iff hn).mpr
    change darbouxWave (physicalDarbouxU L) (ContinuedUP.value .axial ell σ s) 1 = _
    rw [darbouxWave,ContinuedUP.value_derivative .axial ell hell σ s]
    exact he.1.symm.trans (mul_comm _ _)
  have hp : deriv F 1 = deriv Z.value 1 := by
    change deriv (fun X => darbouxWave (physicalDarbouxU (multipoleL ell))
      (ContinuedUP.value .axial ell σ s) X/(γ-s)) 1 = deriv (ContinuedUP.value .polar ell σ s) 1
    rw [((up_darboux_derivative ell hell σ s 1).div_const _).deriv]
    rw [ContinuedUP.value_derivative .axial ell hell σ s,
      ContinuedUP.value_derivative .polar ell hell σ s]
    apply (div_eq_iff hn).mpr
    exact he.2.symm.trans (mul_comm _ _)
  exact complex_scalar_ode_initial_unique
    (a:=fun X => s^2+(physicalZerilli ((L-2)/2) X:ℂ))
    (by have := physical_zerilli_continuous (horizon_mode_lambda_bound ell hell); fun_prop)
    hFd hFdd Z.hasDeriv_value Z.hasDeriv_first 1 hv hp

/-- Actual global-UP two rows at every finite real observer, BOTH banks. -/
theorem up_rows (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) (X : ℝ) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.value .polar ell σ s X =
      ContinuedUP.first .axial ell σ s X+
        physicalDarbouxU (multipoleL ell) X*ContinuedUP.value .axial ell σ s X ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.first .polar ell σ s X =
      (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        ContinuedUP.value .axial ell σ s X+
        physicalDarbouxU (multipoleL ell) X*ContinuedUP.first .axial ell σ s X := by
  have he := up_normalized ell hell hσ hd
  have hv := (div_eq_iff (guards hd _).2.2).mp (congrFun he X)
  have hp := congrArg (fun f : ℝ → ℂ => deriv f X) he
  dsimp only at hp
  rw [((up_darboux_derivative ell hell σ s X).div_const _).deriv] at hp
  have hp' := (div_eq_iff (guards hd _).2.2).mp hp
  rw [ContinuedUP.value_derivative .polar ell hell σ s] at hp'
  dsimp only [darbouxWave] at hv
  rw [ContinuedUP.value_derivative .axial ell hell σ s] at hv
  constructor
  · exact (mul_comm _ _).trans hv.symm
  · rw [←ContinuedUP.value_derivative .axial ell hell σ s]
    exact (mul_comm _ _).trans hp'.symm

end RWZ.ActualBankDarboux
