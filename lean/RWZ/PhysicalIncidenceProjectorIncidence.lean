import RWZ.PhysicalIncidenceProjectorHorizon

namespace RWZ.PhysicalIncidenceProjector
open Set Filter Metric GreenKernel ExteriorJost
open scoped Topology

/-- Actual unnormalized (u,u_X) state, transported from the negative
projector anchor to any fixed finite real X by the physical propagator. -/
noncomputable def hatState (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (R X : ℝ) (s : ℂ) : RadialState :=
  physicalRadialPropagator (physicalPotential p ell) s (-(1/R)) X
    ((hatAt p ell hell R s).1,s*(hatAt p ell hell R s).2)

theorem hatState_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (R : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (fun Y => hatState p ell hell R Y s)
      ((hatState p ell hell R X s).2,
        (s^2+(physicalPotential p ell X:ℂ))*(hatState p ell hell R X s).1) X :=
  physical_radial_propagator_derivative (physical_potential_properties p ell hell).1 s (-(1/R)) X _

theorem hatState_analytic_disk (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => hatState p ell hell R X s) (closedBall (-(R:ℂ)) a) := by
  have hP := physical_radial_propagator_entire (physical_potential_properties p ell hell).1 (-(1/R)) X
  have hc (v : RadialState) : Differentiable ℂ
      (fun s => physicalRadialPropagator (physicalPotential p ell) s (-(1/R)) X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  intro s hs
  have hh := hatAt_analytic_disk p ell hell ha hR s hs
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (hatAt p ell hell R s)).comp
    (f:=fun t : ℂ => hatAt p ell hell R t) hh
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (hatAt p ell hell R s)).comp
    (f:=fun t : ℂ => hatAt p ell hell R t) hh
  have h := (h1.smul ((hc (1,0)).analyticAt s)).add
    ((analyticAt_id.mul h2).smul ((hc (0,1)).analyticAt s))
  convert h using 1
  funext t
  exact physical_radial_propagator_columns (physicalPotential p ell) t (-(1/R)) X _ _

theorem hatState_ordinary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R)
    {s : ℂ} (hs : s ∈ closedBall (-(R:ℂ)) a) (hn : HorizonNonresonant s) (X : ℝ) :
    hatState p ell hell R X s = factor s •
      (canonicalHorizon (horizonArcExpansion p ell hell) s X,
        deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X) := by
  have hs0 := (disk_domain p ell ha hR hs).2.2.2.1
  let H := ContinuedUP.incoming p ell hell s
  have hrep := physical_radial_propagator_reproduces (physical_potential_properties p ell hell).1
    s (-(1/R)) H.hasDeriv_value H.hasDeriv_first X
  have hid : H.value = canonicalHorizon (horizonArcExpansion p ell hell) s :=
    PhysicalIncidence.incoming_eq_old_horizon p ell hell s
  rw [hid] at hrep
  unfold hatState
  rw [hatAt_ordinary p ell hell ha hR hs hn]
  simp only [horizonFloquetCanonicalState,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have hinit : (factor s*canonicalHorizon (horizonArcExpansion p ell hell) s (-1/R),
      s*(factor s*(deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) (-1/R)/s))) =
      factor s • (canonicalHorizon (horizonArcExpansion p ell hell) s (-1/R),
        deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) (-1/R)) := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,smul_eq_mul]
    field_simp [hs0]
  simp only [neg_div] at hinit hrep
  simp only [neg_div]
  rw [hinit,map_smul,hrep]

/-- The same whole-disk exterior collar, on its true ORIGINAL bank,
equals the unchanged actual ContinuedUP in both normalized rows. -/
theorem collar_actual_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0 < a) (hR : threshold p ell a ≤ R)
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (-(R:ℂ)) a)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ s =
      (ContinuedUP.value p ell σ s (1/R),ContinuedUP.first p ell σ s (1/R)/(-s)) := by
  have hdom := disk_domain p ell ha hR hs
  have hh := one_div_pos.mpr hdom.1
  have he := ExteriorCollar.collar_family_physical_bank p ell hell ha hdom.2.1
    PhysicalIncidenceDisk.height_valid hσ hs hd
  have hv := (ContinuedUP.value_eq_spatial p ell hell hσ hdom.2.2.2.1 hd hh).trans
    (RightJost.value_eq_outgoing p ell σ s (1/R))
  have hx : exteriorRayPoint (1/R) 0 σ 0 = ((1/R:ℝ):ℂ) := by simp [exteriorRayPoint]
  have hp := (spatial_jost_derivative_ray p ell hell hh hσ hdom.2.2.2.1 hd 0).deriv
  rw [hx] at hp
  have hf := (ContinuedUP.first_eq_spatial p ell hell hσ hdom.2.2.2.1 hd hh).trans hp
  rw [he]
  exact Prod.ext hv.symm (congrArg (fun v : ℂ => v/(-s)) hf.symm)

/-- Actual regularized incidence at the common POSITIVE anchor +1/R.
The physical horizon was propagated across [-1/R,+1/R] in both rows. -/
noncomputable def hatA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a R σ : ℝ) (s : ℂ) : ℂ :=
  ((hatState p ell hell R (1/R) s).1*
      (ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ s).2+
    ((hatState p ell hell R (1/R) s).2/s)*
      (ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ s).1)/2

theorem hatA_wronskian (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a R σ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    hatA p ell hell a R σ s = RWZ.wronskian
      (hatState p ell hell R (1/R) s).1 (hatState p ell hell R (1/R) s).2
      (ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ s).1
      ((-s)*(ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ s).2)/(-2*s) := by
  unfold hatA RWZ.wronskian
  field_simp [hs]
  ring

theorem hatA_analytic_disk (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R σ : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (hatA p ell hell a R σ) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hdom := disk_domain p ell ha hR hs
  have hH := hatState_analytic_disk p ell hell ha hR (1/R) s hs
  have hU := ExteriorCollar.collar_family_analytic p ell hell ha hdom.2.1
    PhysicalIncidenceDisk.height_valid hσ s hs
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (hatState p ell hell R (1/R) s)).comp
    (f:=fun t : ℂ => hatState p ell hell R (1/R) t) hH
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (hatState p ell hell R (1/R) s)).comp
    (f:=fun t : ℂ => hatState p ell hell R (1/R) t) hH
  have u1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    (ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ s)).comp
    (f:=fun t : ℂ => ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ t) hU
  have u2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    (ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ s)).comp
    (f:=fun t : ℂ => ExteriorCollar.collarFamily p ell a R PhysicalIncidenceDisk.height σ t) hU
  exact ((h1.mul u2).add ((h2.div analyticAt_id hdom.2.2.2.1).mul u1)).div analyticAt_const (by norm_num)

/-- Ordinary NONRESONANT and genuine-bank dictionary only. The lattice
values of the new analytic family are never set by raw canonical values. -/
theorem hatA_ordinary_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0 < a) (hR : threshold p ell a ≤ R)
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (-(R:ℂ)) a)
    (hn : HorizonNonresonant s) (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    hatA p ell hell a R σ s = factor s*PhysicalIncidence.Ainc p ell hell σ s := by
  have hs0 := (disk_domain p ell ha hR hs).2.2.2.1
  rw [PhysicalIncidence.Ainc_at p ell hell σ s (1/R),PhysicalIncidence.incoming_eq_old_horizon]
  unfold hatA
  rw [hatState_ordinary p ell hell ha hR hs hn,collar_actual_overlap p ell hell ha hR hσ hs hd]
  dsimp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,smul_eq_mul,RightJost.horizonValue]
  unfold RWZ.wronskian
  field_simp [hs0]
  ring

/-- Automatic high integer cutoff, requiring no desired physical state
bound and no arithmetic distance from the Matsubara lattice. -/
theorem lattice_cutoff (p : Parity) (ell : ℕ) (a : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → threshold p ell a ≤ (N:ℝ)/2 := by
  obtain ⟨N0,hN⟩ := exists_nat_gt (2*threshold p ell a)
  refine ⟨N0,?_⟩
  intro N hNN
  have hnn : (N0:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNN
  linarith

theorem hatA_all_high_lattice_disks (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a σ : ℝ} (ha : 0 < a) (hσ : σ=1 ∨ σ=-1) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      AnalyticOnNhd ℂ (hatA p ell hell a ((N:ℝ)/2) σ)
        (closedBall (-((N:ℂ)/2)) a) := by
  obtain ⟨N0,hN⟩ := lattice_cutoff p ell a
  refine ⟨N0,?_⟩
  intro N hn
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
    hatA_analytic_disk p ell hell ha (hN N hn) hσ

/-- A nonvacuous genuine-bank approach identifies the analytic center
value with the LIMIT of the regularized actual incidence. This includes
lattice centers and does not use the raw assigned value at the center. -/
theorem hatA_lateral_sequence (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R σ : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun j => factor (strictApproach σ (-(R:ℂ)) j)*
        PhysicalIncidence.Ainc p ell hell σ (strictApproach σ (-(R:ℂ)) j)) atTop
      (𝓝 (hatA p ell hell a R σ (-(R:ℂ)))) := by
  have ht := strict_approach_tendsto σ (-(R:ℂ))
  have hmem : ∀ᶠ j in atTop, strictApproach σ (-(R:ℂ)) j ∈ closedBall (-(R:ℂ)) a :=
    (ht.eventually (isOpen_ball.mem_nhds (mem_ball_self ha))).mono
      (fun _ hs => ball_subset_closedBall hs)
  have hraw : 0 ≤ (ExteriorJost.damping (-(R:ℂ)) σ).re := by
    simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re,Complex.mul_im]
  have hd (j : ℕ) := strict_approach_mem hσ hraw j
  have hf := ((hatA_analytic_disk p ell hell ha hR hσ _
    (mem_closedBall_self ha.le)).continuousAt.tendsto).comp ht
  apply hf.congr'
  filter_upwards [hmem] with j hj
  exact hatA_ordinary_overlap p ell hell ha hR hσ hj (full_kernel_bank_nonresonant (hd j)) (hd j).le

end RWZ.PhysicalIncidenceProjector

#print axioms RWZ.PhysicalIncidenceProjector.hatA_analytic_disk
#print axioms RWZ.PhysicalIncidenceProjector.hatA_ordinary_overlap
