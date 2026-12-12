import RWZ.PhysicalIncidenceSmallTransportEstimate

namespace RWZ.PhysicalIncidenceSmallTransport
open Set Filter Metric GreenKernel
open scoped Topology

theorem physical_state_error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a R : ℝ) (s : ℂ), 0 ≤ a → 2*(a+1) ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ∀ v : RadialState,
        ‖flow (physicalPotential p ell) s (-(1/R)) (1/R) v-exponential s (2/R) v‖ ≤ (C/R^2)*‖v‖ := by
  obtain ⟨C,hC,hb⟩ := physical_operator_error p ell hell
  refine ⟨C,hC,?_⟩
  intro a R s ha hR hs v
  have hpos := (disk_control ha hR hs).2.1
  rw [←free_eq_exponential s (show 0 ≤ 2/R by positivity)]
  change ‖(flow (physicalPotential p ell) s (-(1/R)) (1/R)-free s (2/R)) v‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hb a R s ha hR hs) (norm_nonneg v))

noncomputable def normalizedHat (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (R X : ℝ) (s : ℂ) : RadialState :=
  normalize s (PhysicalIncidenceProjector.hatState p ell hell R X s)

/-- Exact identity with the SAME actual hatted-state finite transport.
This is a proved change of state convention, not a propagator premise. -/
theorem projector_transport (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (R : ℝ) (s : ℂ) :
    flow (physicalPotential p ell) s (-(1/R)) (1/R) (PhysicalIncidenceProjector.hatAt p ell hell R s) =
      normalizedHat p ell hell R (1/R) s := by
  rw [flow_apply]
  simp [normalizedHat,PhysicalIncidenceProjector.hatState,normalize,div_eq_mul_inv,mul_comm]

theorem normalizedHat_analytic_disk (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold p ell a ≤ R) (X : ℝ) :
    AnalyticOnNhd ℂ (normalizedHat p ell hell R X) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hh := PhysicalIncidenceProjector.hatState_analytic_disk p ell hell ha hR X s hs
  have hs0 := (PhysicalIncidenceProjector.disk_domain p ell ha hR hs).2.2.2.1
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    (PhysicalIncidenceProjector.hatState p ell hell R X s)).comp
    (f:=fun t : ℂ => PhysicalIncidenceProjector.hatState p ell hell R X t) hh
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    (PhysicalIncidenceProjector.hatState p ell hell R X s)).comp
    (f:=fun t : ℂ => PhysicalIncidenceProjector.hatState p ell hell R X t) hh
  convert h1.prod (h2.div analyticAt_id hs0) using 1
  funext t
  simp [normalizedHat,normalize,div_eq_mul_inv,mul_comm]

theorem normalizedHat_ordinary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} {s : ℂ} (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold p ell a ≤ R)
    (hs : s ∈ closedBall (-(R:ℂ)) a) (hn : HorizonNonresonant s) (X : ℝ) :
    normalizedHat p ell hell R X s = PhysicalIncidenceProjector.factor s •
      horizonFloquetCanonicalState p ell hell s s X := by
  unfold normalizedHat
  rw [PhysicalIncidenceProjector.hatState_ordinary p ell hell ha hR hs hn X,map_smul]
  congr 1
  simp [normalize,horizonFloquetCanonicalState,div_eq_mul_inv,mul_comm]

/-- The ACTUAL projector seed can be inserted into the arbitrary-state
estimate on the WHOLE disk, with no spectral gap or ordinary-point premise. -/
theorem physical_projector_error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a R : ℝ) (s : ℂ), 0 < a →
      PhysicalIncidenceProjector.threshold p ell a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖normalizedHat p ell hell R (1/R) s-
          exponential s (2/R) (PhysicalIncidenceProjector.hatAt p ell hell R s)‖ ≤
        (C/R^2)*‖PhysicalIncidenceProjector.hatAt p ell hell R s‖ := by
  obtain ⟨C,hC,hb⟩ := physical_state_error p ell hell
  refine ⟨C,hC,?_⟩
  intro a R s ha hR hs
  have hd := PhysicalIncidenceProjector.disk_domain p ell ha hR (mem_closedBall_self ha.le)
  have hr : 2*(a+1) ≤ R := by linarith [hd.2.1]
  rw [←projector_transport]
  exact hb a R s ha.le hr hs _

/-- Identification with the frozen OLD actual disk coefficient on its
ordinary points uses the SAME collar state, including its analytic side.
No raw-bank overlap or desired incidence identity is assumed. -/
theorem hatA_eq_factor_diskA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {n : ℕ} {α b r B σ : ℝ} {s : ℂ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : |b| ≤ B)
    (hR : PhysicalIncidenceProjector.threshold p ell (PhysicalIncidenceDisk.width B r) ≤
      PhysicalIncidenceDisk.scale n α)
    (hs : s ∈ closedBall (horizonDiskCenter n α b) r) (hn : HorizonNonresonant s) :
    PhysicalIncidenceProjector.hatA p ell hell (PhysicalIncidenceDisk.width B r)
        (PhysicalIncidenceDisk.scale n α) σ s =
      PhysicalIncidenceProjector.factor s*PhysicalIncidenceDisk.diskA p ell hell n α r B σ s := by
  have hw := PhysicalIncidenceDisk.width_positive hB hr
  have hbig := PhysicalIncidenceDisk.disk_subset_collar hb hs
  have hs0 := (PhysicalIncidenceProjector.disk_domain p ell hw hR hbig).2.2.2.1
  unfold PhysicalIncidenceProjector.hatA PhysicalIncidenceDisk.diskA
  rw [PhysicalIncidenceProjector.hatState_ordinary p ell hell hw hR hbig hn]
  dsimp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,smul_eq_mul]
  field_simp [hs0]
  ring

theorem bankHatA_eq_bankFactor_diskA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {n : ℕ} {α b r B σ : ℝ} {s : ℂ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : |b| ≤ B)
    (hR : PhysicalIncidenceProjector.threshold p ell (PhysicalIncidenceDisk.width B r) ≤
      PhysicalIncidenceDisk.scale n α)
    (hs : s ∈ closedBall (horizonDiskCenter n α b) r) (hn : HorizonNonresonant s) :
    PhysicalIncidenceProjector.bankHatA p ell hell (PhysicalIncidenceDisk.width B r)
        (PhysicalIncidenceDisk.scale n α) σ s =
      PhysicalIncidenceProjector.bankFactor σ s*PhysicalIncidenceDisk.diskA p ell hell n α r B σ s := by
  unfold PhysicalIncidenceProjector.bankHatA PhysicalIncidenceProjector.bankFactor
  rw [hatA_eq_factor_diskA p ell hell hr hB hb hR hs hn]
  ring

end RWZ.PhysicalIncidenceSmallTransport

#print axioms RWZ.PhysicalIncidenceSmallTransport.physical_projector_error
#print axioms RWZ.PhysicalIncidenceSmallTransport.bankHatA_eq_bankFactor_diskA
