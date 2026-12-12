import RWZ.NIADensitySourceReality

namespace RWZ
open Real Complex Set Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1000000

/-- Exact conjugacy of the ACTUAL real-potential finite propagator, by
finite ODE uniqueness in both state rows. -/
theorem nia_density_propagator_conjugate {V : ℝ → ℝ} (hV : Continuous V)
    (s : ℂ) (a X : ℝ) (v : RadialState) :
    physicalRadialPropagator V (conj s) a X (conj v.1,conj v.2) =
      (conj (physicalRadialPropagator V s a X v).1,conj (physicalRadialPropagator V s a X v).2) := by
  let P := fun Y => physicalRadialPropagator V s a Y v
  let F := fun Y => conj (P Y).1
  let J := fun Y => conj (P Y).2
  have hf (Y : ℝ) : HasDerivAt F (J Y) Y :=
    (Complex.conjCLE:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt Y
      (physical_radial_propagator_derivative hV s a Y v).fst
  have hj (Y : ℝ) : HasDerivAt J (((conj s)^2+(V Y:ℂ))*F Y) Y := by
    have hh := (Complex.conjCLE:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt Y
      (physical_radial_propagator_derivative hV s a Y v).snd
    change HasDerivAt J (conj ((s^2+(V Y:ℂ))*(P Y).1)) Y at hh
    simpa only [map_mul,map_add,map_pow,Complex.conj_ofReal] using hh
  have hd : deriv F=J := funext fun Y => (hf Y).deriv
  have ht := physical_radial_propagator_reproduces hV (conj s) a
    (fun Y => (hf Y).differentiableAt.hasDerivAt)
    (fun Y => by rw [hd]; exact hj Y) X
  rw [hd] at ht
  simpa only [F,J,P,physical_radial_propagator_initial,ContinuousLinearMap.id_apply] using ht

theorem nia_density_frobenius_coeff_conjugate (w : ℕ → ℂ)
    (hw : ∀ m, conj (w m)=w m) (s : ℂ) (m : ℕ) :
    physicalFrobeniusCoeff w (conj s) m=conj (physicalFrobeniusCoeff w s m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [physical_frobenius_unit]
    | succ n =>
      rw [physical_frobenius_step,physical_frobenius_step]
      simp only [map_div₀,map_add,map_mul,map_sum,map_natCast,map_ofNat,hw]
      congr 2
      apply Finset.sum_congr rfl
      intro l hl
      rw [ih l (Finset.mem_Ico.mp hl).2]

theorem nia_density_euler_conjugate (w : ℕ → ℂ) (hw : ∀ m, conj (w m)=w m)
    (s z : ℂ) (k : ℕ) :
    physicalFrobeniusEulerSum w (conj s) k (conj z)=conj (physicalFrobeniusEulerSum w s k z) := by
  unfold physicalFrobeniusEulerSum
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro m
  simp only [map_mul,map_pow,map_natCast,nia_density_frobenius_coeff_conjugate w hw]

theorem nia_density_local_rows_conjugate (w : ℕ → ℂ) (hw : ∀ m, conj (w m)=w m)
    (s : ℂ) (a : ℝ) :
    physicalFrobeniusHorizon w (conj s) a=conj (physicalFrobeniusHorizon w s a) ∧
      physicalFrobeniusHorizonState w (conj s) a=conj (physicalFrobeniusHorizonState w s a) := by
  have he (k : ℕ) : physicalFrobeniusEulerSum w (conj s) k (-Complex.exp (a:ℂ))=
      conj (physicalFrobeniusEulerSum w s k (-Complex.exp (a:ℂ))) := by
    simpa only [map_neg,←Complex.exp_conj,Complex.conj_ofReal] using
      nia_density_euler_conjugate w hw s (-Complex.exp (a:ℂ)) k
  constructor
  · simp only [physicalFrobeniusHorizon,map_mul,←Complex.exp_conj,Complex.conj_ofReal,he]
  · simp only [physicalFrobeniusHorizonState,map_mul,map_add,←Complex.exp_conj,Complex.conj_ofReal,he]

/-- Exact assigned-state conjugacy of the actual canonical family. The
physical meromorphic interpretation at a horizon pole remains separate. -/
theorem nia_density_canonical_conjugate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (X : ℝ) :
    canonicalHorizonState (horizonUpperModesExpansion p ell hell) (conj s) X =
      (conj (canonicalHorizonState (horizonUpperModesExpansion p ell hell) s X).1,
       conj (canonicalHorizonState (horizonUpperModesExpansion p ell hell) s X).2) := by
  let d := horizonUpperModesExpansion p ell hell
  have hi := nia_density_local_rows_conjugate d.w (nia_density_expansion_coeff_real p ell hell) s
    (horizonExpansionAnchor d)
  change physicalRadialPropagator d.V (conj s) (horizonExpansionAnchor d) X _ = _
  rw [hi.1,hi.2]
  exact nia_density_propagator_conjugate d.continuous s (horizonExpansionAnchor d) X
    (physicalFrobeniusHorizon d.w s (horizonExpansionAnchor d),
      physicalFrobeniusHorizonState d.w s (horizonExpansionAnchor d))

theorem nia_density_horizon_real (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s X : ℝ) :
    conj ((ContinuedUP.incoming p ell hell (s:ℂ)).value X)=
      (ContinuedUP.incoming p ell hell (s:ℂ)).value X ∧
    conj (deriv (ContinuedUP.incoming p ell hell (s:ℂ)).value X)=
      deriv (ContinuedUP.incoming p ell hell (s:ℂ)).value X := by
  have hc := nia_density_canonical_conjugate p ell hell (s:ℂ) X
  rw [Complex.conj_ofReal] at hc
  constructor
  · exact (congrArg Prod.fst hc).symm
  · have ht := (congrArg Prod.snd hc).symm
    change conj (deriv (canonicalHorizon _ (s:ℂ)) X)=deriv (canonicalHorizon _ (s:ℂ)) X
    change conj (deriv (continuedHorizon (horizonUpperModesExpansion p ell hell).V
      (horizonUpperModesExpansion p ell hell).w (horizonExpansionAnchor (horizonUpperModesExpansion p ell hell)) (s:ℂ)) X) =
      deriv (continuedHorizon (horizonUpperModesExpansion p ell hell).V
        (horizonUpperModesExpansion p ell hell).w (horizonExpansionAnchor (horizonUpperModesExpansion p ell hell)) (s:ℂ)) X
    rw [(continued_horizon_derivative (horizonUpperModesExpansion p ell hell).continuous
      (horizonUpperModesExpansion p ell hell).w (horizonExpansionAnchor _) (s:ℂ) X).deriv]
    exact ht

end RWZ
