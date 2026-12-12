import RWZ.PhysicalQNMExcitationReflected
import RWZ.PhysicalQNMZeros

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

theorem hatB_analytic_disk (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R) :
    AnalyticOnNhd ℂ (hatB ell hell R) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hs
  have hD := opposite_state_analytic ell hell (1/R) hd.2.2.1
  have hH := PhysicalIncidenceProjector.hatState_analytic_disk .axial ell hell ha hR (1/R) s hs
  have hD1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (oppositeState ell s (1/R))).comp
    (f:=fun t => oppositeState ell t (1/R)) hD
  have hD2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (oppositeState ell s (1/R))).comp
    (f:=fun t => oppositeState ell t (1/R)) hD
  have hH1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    (PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) s)).comp
    (f:=fun t => PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) t) hH
  have hH2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    (PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) s)).comp
    (f:=fun t => PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) t) hH
  exact ((hD1.mul hH2).sub (hH1.mul hD2)).div (by fun_prop)
    (mul_ne_zero (by norm_num) hd.2.2.2.1)

/-- Genuine original-bank identity. The opposite UHP unit state is the
actual opposite-bank UP here, and the hatted horizon is the SAME canonical
state times its regularizer at ordinary points. -/
theorem hatB_overlap (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R)
    (hs : s ∈ closedBall (-(R:ℂ)) a) (hn : HorizonNonresonant s)
    (hd : 0 ≤ (ExteriorJost.damping s 1).re) :
    hatB ell hell R s = PhysicalIncidenceProjector.factor s*PhysicalIncidence.Aref .axial ell hell 1 s := by
  have hdom := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hs
  have ho := opposite_actual_bank ell hell hdom.2.2.1 hd (1/R)
  have hv := congrArg Prod.fst ho
  have hp := congrArg Prod.snd ho
  change opposite ell s (1/R) = ContinuedUP.value .axial ell (-1) (-s) (1/R) at hv
  change deriv (opposite ell s) (1/R) = ContinuedUP.first .axial ell (-1) (-s) (1/R) at hp
  rw [hatB,hv,hp,PhysicalIncidenceProjector.hatState_ordinary .axial ell hell ha hR hs hn,
    PhysicalIncidence.Aref_at .axial ell hell 1 s (1/R),PhysicalIncidence.incoming_eq_old_horizon]
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,smul_eq_mul,neg_one_mul]
  dsimp [RWZ.wronskian,RightJost.horizonValue]
  ring

theorem factor_cancellation_at_zero (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R)
    (hs : s ∈ ball (-(R:ℂ)) a) (hb : s ∈ ExteriorJost.rayDampingDomain 1)
    (hf : PhysicalIncidenceProjector.factor s ≠ 0)
    (hz : PhysicalIncidence.Ainc .axial ell hell 1 s = 0) :
    PhysicalIncidence.Aref .axial ell hell 1 s/deriv (PhysicalIncidence.Ainc .axial ell hell 1) s =
      hatB ell hell R s/deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s := by
  have hd := PhysicalQNMZeros.family_derivative_at_incidence_zero ell hell ha hR hs hb hz
  change deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s = _ at hd
  rw [hatB_overlap ell hell ha hR (ball_subset_closedBall hs) (full_kernel_bank_nonresonant hb) hb.le,hd]
  exact (mul_div_mul_left _ _ hf).symm

noncomputable def excitation (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) : ℂ :=
  PhysicalIncidence.Aref .axial ell hell 1 s/(2*s*deriv (PhysicalIncidence.Ainc .axial ell hell 1) s)

noncomputable def hattedExcitation (ell : ℕ) (hell : 2 ≤ ell) (a R : ℝ) (s : ℂ) : ℂ :=
  hatB ell hell R s/(2*s*deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s)

theorem excitation_eq_hatted (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R)
    (hs : s ∈ ball (-(R:ℂ)) a) (hb : s ∈ ExteriorJost.rayDampingDomain 1)
    (hf : PhysicalIncidenceProjector.factor s ≠ 0)
    (hz : PhysicalIncidence.Ainc .axial ell hell 1 s = 0) :
    excitation ell hell s = hattedExcitation ell hell a R s := by
  have he := congrArg (fun v : ℂ => v/(2*s))
    (factor_cancellation_at_zero ell hell ha hR hs hb hf hz)
  simpa only [excitation,hattedExcitation,div_div,mul_comm,mul_left_comm,mul_assoc] using he

end RWZ.PhysicalQNMExcitation
