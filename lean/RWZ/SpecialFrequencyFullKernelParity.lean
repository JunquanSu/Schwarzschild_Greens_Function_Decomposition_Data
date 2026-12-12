import RWZ.SpecialFrequencyFullKernelAnalytic

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1800000

theorem full_kernel_incoming_polar (s : ℂ) :
    (ContinuedUP.incoming .polar 2 (by norm_num) s).value =
      physicalZerilliCanonicalHorizon 2 (by norm_num) s := by
  change canonicalHorizon (physicalZerilliExpansion ((multipoleL 2-2)/2) (horizon_mode_lambda_bound 2 (by norm_num))) s = _
  norm_num [multipoleL]
  rfl

/-- Actual canonical IN Darboux continuation on each strict bank. The
analytic inputs come from the constructed Frobenius/propagator state;
the identity theorem is consumed from ExteriorParity. -/
theorem full_kernel_incoming_parity {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) {s : ℂ}
    (hd : s ∈ rayDampingDomain σ) :
    (4+s)*(ContinuedUP.incoming .polar 2 (by norm_num) s).value X =
      deriv (ContinuedUP.incoming .axial 2 (by norm_num) s).value X+
      physicalDarbouxU 6 X*(ContinuedUP.incoming .axial 2 (by norm_num) s).value X := by
  let R := horizonUpperModesExpansion .axial 2 (by norm_num)
  let Z := horizonUpperModesExpansion .polar 2 (by norm_num)
  have hRa : AnalyticOnNhd ℂ (fun s => canonicalHorizon R s X) (rayDampingDomain σ) :=
    fun s hs => (full_kernel_canonical_rows_analytic R X σ hs).1
  have hRp : AnalyticOnNhd ℂ (fun s => deriv (canonicalHorizon R s) X) (rayDampingDomain σ) :=
    fun s hs => (full_kernel_canonical_rows_analytic R X σ hs).2
  have hZa : AnalyticOnNhd ℂ (fun s => canonicalHorizon Z s X) (rayDampingDomain σ) :=
    fun s hs => (full_kernel_canonical_rows_analytic Z X σ hs).1
  apply exterior_parity_identity hσ
    (fun t ht => (analyticAt_const.add analyticAt_id).mul (hZa t ht))
    (fun t ht => (hRp t ht).add (analyticAt_const.mul (hRa t ht))) _ hd
  intro t ht htr
  have he := congrFun (physical_canonical_in_parity (by norm_num : (6:ℝ) ≤ 6) t htr) X
  have hn : (4:ℂ)+t ≠ 0 := by intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  have hv := (div_eq_iff hn).mp (show darbouxWave (physicalDarbouxU 6)
      (physicalRWCanonicalHorizon 6 t) X/(4+t) =
      physicalZerilliCanonicalHorizon 2 (by norm_num) t X by convert he using 1 <;> norm_num [darbouxGamma])
  change (4+t)*(ContinuedUP.incoming .polar 2 (by norm_num) t).value X =
    deriv (ContinuedUP.incoming .axial 2 (by norm_num) t).value X+
    physicalDarbouxU 6 X*(ContinuedUP.incoming .axial 2 (by norm_num) t).value X
  rw [full_kernel_incoming_rw,full_kernel_incoming_polar]
  dsimp [darbouxWave] at hv
  exact (mul_comm _ _).trans hv.symm

/-- Derivative row is derived by differentiating the proved field identity
and the actual equations. No frequency-derivative premise is involved. -/
theorem full_kernel_incoming_parity_first {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) {s : ℂ}
    (hd : s ∈ rayDampingDomain σ) :
    (4+s)*deriv (ContinuedUP.incoming .polar 2 (by norm_num) s).value X =
      (physicalDarbouxU 6 X^2-16+s^2)*(ContinuedUP.incoming .axial 2 (by norm_num) s).value X+
      physicalDarbouxU 6 X*deriv (ContinuedUP.incoming .axial 2 (by norm_num) s).value X := by
  let H := ContinuedUP.incoming .axial 2 (by norm_num) s
  let Z := ContinuedUP.incoming .polar 2 (by norm_num) s
  have he : (fun Y => (4+s)*Z.value Y) = darbouxWave (physicalDarbouxU 6) H.value :=
    funext (fun Y => full_kernel_incoming_parity hσ Y hd)
  have hz := Z.hasDeriv_value X |>.const_mul (4+s)
  have hH := H.hasDeriv_first X
  norm_num [physicalPotential,multipoleL] at hH
  have hdR := hH.add ((physical_darboux_complex_derivative (by norm_num : (6:ℝ) ≤ 6) X).mul (H.hasDeriv_value X))
  have hf := (physical_darboux_complex_factorization (by norm_num : (6:ℝ) ≤ 6) X).1
  rw [(physical_darboux_complex_derivative (by norm_num) X).deriv] at hf
  norm_num [darbouxGamma] at hf
  have hdR' : HasDerivAt (darbouxWave (physicalDarbouxU 6) H.value)
      ((physicalDarbouxU 6 X^2-16+s^2)*H.value X+physicalDarbouxU 6 X*deriv H.value X) X := by
    convert hdR using 1
    linear_combination -H.value X*hf
  rw [←he] at hdR'
  exact hz.unique hdR'

/-- Actual outgoing parity at the finite anchor, consumed from Pasteur's
closed ExteriorParity rows and Locke's state identification. -/
theorem full_kernel_up_parity_anchor {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ}
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    (4-s)*ContinuedUP.value .polar 2 σ s 1 =
      ContinuedUP.first .axial 2 σ s 1+physicalDarbouxU 6 1*ContinuedUP.value .axial 2 σ s 1 ∧
    (4-s)*ContinuedUP.first .polar 2 σ s 1 =
      (physicalDarbouxU 6 1^2-16+s^2)*ContinuedUP.value .axial 2 σ s 1+
        physicalDarbouxU 6 1*ContinuedUP.first .axial 2 σ s 1 := by
  have he := exterior_parity_closed_state 2 (by norm_num) hσ (by norm_num : (0:ℝ)<1) hs hd
  have hR := ContinuedUP.state_eq_spatial .axial 2 (by norm_num) hσ hs hd (by norm_num : (0:ℝ)<1)
  have hZ := ContinuedUP.state_eq_spatial .polar 2 (by norm_num) hσ hs hd (by norm_num : (0:ℝ)<1)
  rw [show ContinuedUP.value .axial 2 σ s 1 = RightJost.value .axial 2 σ s 1 from congrArg Prod.fst hR,
    show ContinuedUP.first .axial 2 σ s 1 = RightJost.first .axial 2 σ s 1 from congrArg Prod.snd hR,
    show ContinuedUP.value .polar 2 σ s 1 = RightJost.value .polar 2 σ s 1 from congrArg Prod.fst hZ,
    show ContinuedUP.first .polar 2 σ s 1 = RightJost.first .polar 2 σ s 1 from congrArg Prod.snd hZ]
  convert he using 1 <;> norm_num [multipoleL,darbouxGamma]

/-- W_Z=W_RW is proved for the ordinary actual continued families on a
strict bank. No desired W equality, AS value or kernel limit is input. -/
theorem full_kernel_W_parity {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ}
    (hd : s ∈ rayDampingDomain σ) :
    ContinuedUP.fullW .polar 2 (by norm_num) σ s = ContinuedUP.fullW .axial 2 (by norm_num) σ s := by
  have hs : s ≠ 0 := by intro he; subst s; norm_num [rayDampingDomain,damping] at hd
  have hp := full_kernel_up_parity_anchor hσ hs hd.le
  have hi0 := full_kernel_incoming_parity hσ 1 hd
  have hi1 := full_kernel_incoming_parity_first hσ 1 hd
  have ha := exterior_parity_W_action (physicalDarbouxU 6 1) 4 s
    ((ContinuedUP.incoming .axial 2 (by norm_num) s).value 1)
    (deriv (ContinuedUP.incoming .axial 2 (by norm_num) s).value 1)
    (ContinuedUP.value .axial 2 σ s 1) (ContinuedUP.first .axial 2 σ s 1)
  norm_num only [show (4:ℂ)^2=16 by norm_num] at ha
  rw [←hi0,←hi1,←hp.1,←hp.2] at ha
  have hm : (4:ℂ)+s ≠ 0 := by
    intro he
    have hh : s = -4 := by linear_combination he
    subst s
    norm_num [rayDampingDomain,damping,speed,Complex.mul_re] at hd
  have hmp : (4:ℂ)-s ≠ 0 := exterior_parity_strict_factor hd 4
  have hscale : ((4+s)*(4-s))*ContinuedUP.fullW .polar 2 (by norm_num) σ s =
      ((4+s)*(4-s))*ContinuedUP.fullW .axial 2 (by norm_num) σ s := by
    rw [ContinuedUP.fullW_at _ _ _ _ _ 1,ContinuedUP.fullW_at .axial 2 (by norm_num) σ s 1]
    unfold wronskian at ha ⊢
    linear_combination ha
  exact mul_left_cancel₀ (mul_ne_zero hm hmp) hscale

end RWZ
#print axioms RWZ.full_kernel_W_parity
