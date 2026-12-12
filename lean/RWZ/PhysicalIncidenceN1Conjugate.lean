import RWZ.PhysicalIncidenceN1Incidence

namespace RWZ.PhysicalIncidenceN1
open Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

theorem reflected_differentiableAt {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f (conj s)) :
    DifferentiableAt ℂ (fun z => conj (f (conj z))) s := by
  have hr := Complex.conjCLE.hasFDerivAt.comp s
    ((hf.hasFDerivAt.restrictScalars ℝ).comp s Complex.conjCLE.hasFDerivAt)
  refine ⟨(conj (deriv f (conj s))) • ContinuousLinearMap.id ℂ ℂ,
    hasFDerivAt_of_restrictScalars ℝ hr ?_⟩
  ext v
  change conj (deriv f (conj s))*v = conj ((fderiv ℂ f (conj s)) (conj v))
  rw [hf.hasDerivAt.hasFDerivAt.fderiv]
  simp [smul_eq_mul,mul_comm]

theorem reflected_analyticAt {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f (conj s)) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have he := (Complex.continuous_conj.tendsto s).eventually
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hf)
  exact he.mono (fun z hz => reflected_differentiableAt hz)

theorem conjugate_disk {a R : ℝ} {s : ℂ} (hs : s ∈ closedBall (-(R:ℂ)) a) :
    conj s ∈ closedBall (-(R:ℂ)) a := by
  rw [mem_closedBall] at hs ⊢
  have he : conj (-(R:ℂ)) = -(R:ℂ) := by simp
  rw [←he,Complex.dist_conj_conj]
  exact hs

theorem incoming_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (X : ℝ) :
    ((ContinuedUP.incoming p ell hell s).value X,deriv (ContinuedUP.incoming p ell hell s).value X) =
      canonicalHorizonState (horizonUpperModesExpansion p ell hell) s X := by
  have hd := (continued_horizon_derivative (horizonUpperModesExpansion p ell hell).continuous
    (horizonUpperModesExpansion p ell hell).w (horizonExpansionAnchor (horizonUpperModesExpansion p ell hell)) s X).deriv
  apply Prod.ext
  · rfl
  · exact hd

/-- Conjugacy of the ACTUAL global canonical-H / continued-UP coefficient,
on its original bank. No conclusion at assigned resonant values is used. -/
theorem incidence_conjugate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s 1).re) :
    PhysicalIncidence.Ainc p ell hell (-1) (conj s) = conj (PhysicalIncidence.Ainc p ell hell 1 s) := by
  have hu := nia_density_up_state_conjugate p ell hell (σ:=1) (Or.inl rfl) hs hd 0
  have hh := nia_density_canonical_conjugate p ell hell s 0
  have h0 := incoming_state p ell hell s 0
  have h1 := incoming_state p ell hell (conj s) 0
  rw [←h0,←h1] at hh
  have hh1 := congrArg Prod.fst hh
  have hh2 := congrArg Prod.snd hh
  have hu1 := congrArg Prod.fst hu
  have hu2 := congrArg Prod.snd hu
  rw [PhysicalIncidence.Ainc_at p ell hell (-1) (conj s) 0,
    PhysicalIncidence.Ainc_at p ell hell 1 s 0]
  change ContinuedUP.value p ell (-1) (conj s) 0 = conj (ContinuedUP.value p ell 1 s 0) at hu1
  change ContinuedUP.first p ell (-1) (conj s) 0 = conj (ContinuedUP.first p ell 1 s 0) at hu2
  simp only [neg_one_mul,Prod.fst,Prod.snd] at hh1 hh2 hu1 hu2
  rw [RWZ.wronskian,RWZ.wronskian,hh1,hh2,hu1,hu2]
  simp only [map_div₀,map_sub,map_mul,map_neg,map_ofNat]

theorem bank_factor_conjugate (s : ℂ) :
    PhysicalIncidenceProjector.bankFactor (-1) (conj s) =
      conj (PhysicalIncidenceProjector.bankFactor 1 s) := by
  rw [PhysicalIncidenceProjector.bankFactor_minus,PhysicalIncidenceProjector.bankFactor_plus]
  simp only [map_sub,map_one,map_ofNat,←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
  congr 2
  ring

end RWZ.PhysicalIncidenceN1
