import RWZ.NIAHighFrequencyActualGerms

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

theorem phase_factor_reflection (s : ℂ) :
    conj (normalizingPhase (conj s)*PhysicalIncidenceProjector.factor (conj s))=
      normalizingPhase s*PhysicalIncidenceProjector.factor s := by
  have hm : conj (horizonFloquetMultiplier (conj s))=(horizonFloquetMultiplier s)⁻¹ := by
    simpa only [PhysicalIncidenceN1.mu] using PhysicalIncidenceN1.multiplier_conjugate s
  have hf := PhysicalIncidenceN1.bank_factor_conjugate (conj s)
  simp only [map_neg,Complex.conj_conj,PhysicalIncidenceProjector.bankFactor,
    PhysicalIncidenceProjector.bankScale,show (-1:ℝ)≠1 by norm_num,if_false,if_true,one_mul] at hf
  unfold normalizingPhase
  rw [map_mul,map_div₀,hm,hf.symm]
  simp only [map_mul,map_ofNat,Complex.conj_I]
  field_simp [PhysicalIncidenceProjector.multiplier_nonzero s,Complex.I_ne_zero]
  ring

theorem normalized_h_analytic_disk (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R) (X : ℝ) :
    AnalyticOnNhd ℂ (normalizedH p ell hell R X) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hp : AnalyticAt ℂ normalizingPhase s := by
    have hm : AnalyticAt ℂ horizonFloquetMultiplier s := by unfold horizonFloquetMultiplier;fun_prop
    exact hm.div analyticAt_const (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hh := PhysicalIncidenceProjector.hatState_analytic_disk p ell hell ha hR X s hs
  have hv := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    (PhysicalIncidenceProjector.hatState p ell hell R X s)).comp
    (f:=fun t : ℂ => PhysicalIncidenceProjector.hatState p ell hell R X t) hh
  exact hp.mul hv

theorem normalized_h_ordinary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} {s : ℂ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hs : s∈closedBall (-(R:ℂ)) a) (hn : HorizonNonresonant s) (X : ℝ) :
    normalizedH p ell hell R X s=
      (normalizingPhase s*PhysicalIncidenceProjector.factor s)*
        (ContinuedUP.incoming p ell hell s).value X := by
  unfold normalizedH
  rw [PhysicalIncidenceProjector.hatState_ordinary p ell hell ha hR hs hn X]
  change normalizingPhase s*(PhysicalIncidenceProjector.factor s*
    (ContinuedUP.incoming p ell hell s).value X)=_
  ring

theorem normalized_h_upper_reflection (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} {s : ℂ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hs : s∈closedBall (-(R:ℂ)) a) (hi : 0<s.im) (X : ℝ) :
    conj (normalizedH p ell hell R X (conj s))=normalizedH p ell hell R X s := by
  have hm : 0<(damping s (-1)).re := by simpa [damping,speed,Complex.mul_re] using hi
  have hp : 0<(damping (conj s) 1).re := by simpa [damping,speed,Complex.mul_re] using hi
  have hc := PhysicalIncidenceN1.conjugate_disk hs
  rw [normalized_h_ordinary p ell hell ha hR hc (full_kernel_bank_nonresonant hp) X,
    normalized_h_ordinary p ell hell ha hR hs (full_kernel_bank_nonresonant hm) X,map_mul,
    phase_factor_reflection]
  have hh := nia_density_canonical_conjugate p ell hell s X
  rw [←PhysicalIncidenceN1.incoming_state p ell hell s X,
    ←PhysicalIncidenceN1.incoming_state p ell hell (conj s) X] at hh
  have hv := congrArg Prod.fst hh
  dsimp only [Prod.fst] at hv
  rw [hv,Complex.conj_conj]

/-- Exact Schwarz reflection of the actual normalized gap-free horizon
on the WHOLE disk. Equality first holds on a genuine open bank; analytic
uniqueness supplies the lattice, never an uncontrolled epsilon limit. -/
theorem normalized_h_whole_reflection (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R) (X : ℝ) :
    EqOn (normalizedH p ell hell R X)
      (fun s => conj (normalizedH p ell hell R X (conj s))) (closedBall (-(R:ℂ)) a) := by
  have hh := normalized_h_analytic_disk p ell hell ha hR X
  have hg : AnalyticOnNhd ℂ (fun s => conj (normalizedH p ell hell R X (conj s)))
      (closedBall (-(R:ℂ)) a) := fun s hs =>
    PhysicalIncidenceN1.reflected_analyticAt (hh _ (PhysicalIncidenceN1.conjugate_disk hs))
  let z : ℂ := -(R:ℂ)+Complex.I*((a/2:ℝ):ℂ)
  have hz : z∈ball (-(R:ℂ)) a := by
    rw [mem_ball,dist_eq_norm]
    simp only [z,add_sub_cancel_left,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos ha)]
    linarith
  have hzi : 0<z.im := by dsimp [z];simp;linarith
  have he : normalizedH p ell hell R X =ᶠ[𝓝 z]
      (fun s => conj (normalizedH p ell hell R X (conj s))) := by
    have hb : ∀ᶠ s in 𝓝 z, s∈ball (-(R:ℂ)) a := isOpen_ball.mem_nhds hz
    have hi : ∀ᶠ s : ℂ in 𝓝 z, 0<s.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzi
    filter_upwards [hb,hi] with s hs hsi
    exact (normalized_h_upper_reflection p ell hell ha hR (ball_subset_closedBall hs) hsi X).symm
  exact hh.eqOn_of_preconnected_of_eventuallyEq hg (convex_closedBall _ _).isPreconnected
    (ball_subset_closedBall hz) he

theorem normalized_h_real (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R ν : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hs : -(ν:ℂ)∈closedBall (-(R:ℂ)) a) (X : ℝ) :
    conj (normalizedH p ell hell R X (-(ν:ℂ)))=normalizedH p ell hell R X (-(ν:ℂ)) := by
  have hh := normalized_h_whole_reflection p ell hell ha hR X hs
  simpa only [map_neg,Complex.conj_ofReal] using hh.symm

end RWZ.NIAHighFrequency
