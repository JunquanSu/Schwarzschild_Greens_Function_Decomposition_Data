import RWZ.GeneralASWalkEvaluationKernelRW

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem wae_incoming_axial (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    (ContinuedUP.incoming .axial ell hell s).value=physicalRWCanonicalHorizon (multipoleL ell) s := rfl

theorem wae_incoming_polar (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    (ContinuedUP.incoming .polar ell hell s).value=
      physicalZerilliCanonicalHorizon ((multipoleL ell-2)/2) (horizon_mode_lambda_bound ell hell) s := rfl

theorem wae_incoming_parity (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (X : ℝ) {s : ℂ} (hd : s∈rayDampingDomain σ) :
    ((darbouxGamma (multipoleL ell):ℂ)+s)*(ContinuedUP.incoming .polar ell hell s).value X=
      deriv (ContinuedUP.incoming .axial ell hell s).value X+
        physicalDarbouxU (multipoleL ell) X*(ContinuedUP.incoming .axial ell hell s).value X := by
  let R := horizonUpperModesExpansion .axial ell hell
  let Z := horizonUpperModesExpansion .polar ell hell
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
  have hL := multipole_L_bound ell hell
  have he := congrFun (physical_canonical_in_parity hL t htr) X
  have hn : (darbouxGamma (multipoleL ell):ℂ)+t≠0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    have := special_gamma_positive hL
    linarith
  have hv := (div_eq_iff hn).mp he
  change ((darbouxGamma (multipoleL ell):ℂ)+t)*(ContinuedUP.incoming .polar ell hell t).value X=
    deriv (ContinuedUP.incoming .axial ell hell t).value X+
      physicalDarbouxU (multipoleL ell) X*(ContinuedUP.incoming .axial ell hell t).value X
  rw [wae_incoming_axial,wae_incoming_polar]
  exact (mul_comm _ _).trans hv.symm

theorem wae_incoming_parity_first (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (X : ℝ) {s : ℂ} (hd : s∈rayDampingDomain σ) :
    ((darbouxGamma (multipoleL ell):ℂ)+s)*deriv (ContinuedUP.incoming .polar ell hell s).value X=
      (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        (ContinuedUP.incoming .axial ell hell s).value X+
        physicalDarbouxU (multipoleL ell) X*deriv (ContinuedUP.incoming .axial ell hell s).value X := by
  let H := ContinuedUP.incoming .axial ell hell s
  let Z := ContinuedUP.incoming .polar ell hell s
  have he : (fun Y => ((darbouxGamma (multipoleL ell):ℂ)+s)*Z.value Y)=
      darbouxWave (physicalDarbouxU (multipoleL ell)) H.value :=
    funext (fun Y => wae_incoming_parity ell hell hσ Y hd)
  have hz := Z.hasDeriv_value X |>.const_mul ((darbouxGamma (multipoleL ell):ℂ)+s)
  have hH := H.hasDeriv_first X
  change HasDerivAt (deriv H.value) ((s^2+(physicalRW (multipoleL ell) X:ℂ))*H.value X) X at hH
  have hdR := hH.add ((physical_darboux_complex_derivative (multipole_L_bound ell hell) X).mul (H.hasDeriv_value X))
  have hf := (physical_darboux_complex_factorization (multipole_L_bound ell hell) X).1
  rw [(physical_darboux_complex_derivative (multipole_L_bound ell hell) X).deriv] at hf
  have hdR' : HasDerivAt (darbouxWave (physicalDarbouxU (multipoleL ell)) H.value)
      ((physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*H.value X+
        physicalDarbouxU (multipoleL ell) X*deriv H.value X) X := by
    convert hdR using 1
    linear_combination -H.value X*hf
  rw [←he] at hdR'
  exact hz.unique hdR'

theorem wae_up_parity_anchor (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    {s : ℂ} (hs : s≠0) (hd : 0≤(damping s σ).re) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.value .polar ell σ s 1=
      ContinuedUP.first .axial ell σ s 1+physicalDarbouxU (multipoleL ell) 1*ContinuedUP.value .axial ell σ s 1 ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.first .polar ell σ s 1=
      (physicalDarbouxU (multipoleL ell) 1^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        ContinuedUP.value .axial ell σ s 1+physicalDarbouxU (multipoleL ell) 1*ContinuedUP.first .axial ell σ s 1 := by
  have he := exterior_parity_closed_state ell hell hσ (by norm_num : (0:ℝ)<1) hs hd
  have hR := ContinuedUP.state_eq_spatial .axial ell hell hσ hs hd (by norm_num : (0:ℝ)<1)
  have hZ := ContinuedUP.state_eq_spatial .polar ell hell hσ hs hd (by norm_num : (0:ℝ)<1)
  rw [show ContinuedUP.value .axial ell σ s 1=RightJost.value .axial ell σ s 1 from congrArg Prod.fst hR,
    show ContinuedUP.first .axial ell σ s 1=RightJost.first .axial ell σ s 1 from congrArg Prod.snd hR,
    show ContinuedUP.value .polar ell σ s 1=RightJost.value .polar ell σ s 1 from congrArg Prod.fst hZ,
    show ContinuedUP.first .polar ell σ s 1=RightJost.first .polar ell σ s 1 from congrArg Prod.snd hZ]
  exact he

theorem wae_W_parity (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    {s : ℂ} (hd : s∈rayDampingDomain σ) :
    ContinuedUP.fullW .polar ell hell σ s=ContinuedUP.fullW .axial ell hell σ s := by
  have hs : s≠0 := by intro he; subst s; simp [rayDampingDomain,damping] at hd
  have hp := wae_up_parity_anchor ell hell hσ hs hd.le
  have hi0 := wae_incoming_parity ell hell hσ 1 hd
  have hi1 := wae_incoming_parity_first ell hell hσ 1 hd
  have ha := exterior_parity_W_action (physicalDarbouxU (multipoleL ell) 1) (darbouxGamma (multipoleL ell)) s
    ((ContinuedUP.incoming .axial ell hell s).value 1) (deriv (ContinuedUP.incoming .axial ell hell s).value 1)
    (ContinuedUP.value .axial ell σ s 1) (ContinuedUP.first .axial ell σ s 1)
  rw [←hi0,←hi1,←hp.1,←hp.2] at ha
  have hm : (darbouxGamma (multipoleL ell):ℂ)+s≠0 := by
    intro he
    have hh : s=waeAS ell := by dsimp [waeAS]; linear_combination he
    subst s
    change 0<(damping (waeAS ell) σ).re at hd
    rw [wae_as_damping ell hell hσ] at hd
    linarith
  have hmp : (darbouxGamma (multipoleL ell):ℂ)-s≠0 := exterior_parity_strict_factor hd _
  apply mul_left_cancel₀ (mul_ne_zero hm hmp)
  rw [ContinuedUP.fullW_at _ _ _ _ _ 1,ContinuedUP.fullW_at .axial ell hell σ s 1]
  unfold wronskian at ha ⊢
  linear_combination ha

end RWZ
