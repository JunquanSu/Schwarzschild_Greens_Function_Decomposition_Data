import RWZ.PhysicalIncidenceDiskGeometry

/-! The actual whole-disk incidence uses the fixed-geometry analytic
collar, not raw ContinuedUP outside its damping domain. The two coincide
only where the actual bank overlap theorem applies.
-/
namespace RWZ.PhysicalIncidenceDisk
open Set Filter Metric GreenKernel ExteriorJost
open scoped Topology

noncomputable def diskA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (a r B σ : ℝ) (s : ℂ) : ℂ :=
  (canonicalHorizon (horizonArcExpansion p ell hell) s (1/scale n a)*
      (ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s).2+
    (deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) (1/scale n a)/s)*
      (ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s).1)/2

/-- The normalized collar second row is U_X/(-s); this exact PLUS sign
and factor 1/2 are the actual W(H,U)/(-2s) normalization. -/
theorem diskA_wronskian (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (a r B σ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    diskA p ell hell n a r B σ s =
      RWZ.wronskian (canonicalHorizon (horizonArcExpansion p ell hell) s (1/scale n a))
        (deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) (1/scale n a))
        (ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s).1
        ((-s)*(ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s).2)/(-2*s) := by
  unfold diskA RWZ.wronskian
  field_simp [hs]
  ring

theorem diskA_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (a b r B : ℝ) (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : |b| ≤ B)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (hR : 8*(width B r+1) ≤ scale n a) :
    AnalyticOnNhd ℂ (diskA p ell hell n a r B σ) (closedBall (horizonDiskCenter n a b) r) := by
  have hH := horizon_disk_bounds_disk_analytic p ell hell n a b r ha ha' (1/scale n a)
  have hq := (ExteriorCollar.collar_family_analytic p ell hell
    (width_positive hB hr) hR height_valid hσ).mono (disk_subset_collar hb)
  intro s hs
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    (ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s)).comp
    (f:=fun t : ℂ => ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ t) (hq s hs)
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    (ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s)).comp
    (f:=fun t : ℂ => ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ t) (hq s hs)
  exact (((hH.1 s hs).mul h2).add ((hH.2 s hs).mul h1)).div analyticAt_const (by norm_num)

theorem collar_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {n : ℕ} {a b r B σ : ℝ} {s : ℂ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : |b| ≤ B)
    (hσ : σ=1 ∨ σ=-1) (hR : 8*(width B r+1) ≤ scale n a)
    (hs : s ∈ closedBall (horizonDiskCenter n a b) r)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s =
      (ContinuedUP.value p ell σ s (1/scale n a),
        ContinuedUP.first p ell σ s (1/scale n a)/(-s)) := by
  have hw := width_positive hB hr
  have hbig := disk_subset_collar hb hs
  have hn : ‖s+(scale n a:ℂ)‖ ≤ width B r := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hbig
  have hs0 := (ExteriorCollar.collar_disk_frequency_control hw hR hn).2.1
  have hh : 0 < 1/scale n a := one_div_pos.mpr (scale_positive hw hR)
  have he := ExteriorCollar.collar_family_physical_bank p ell hell hw hR height_valid hσ hbig hd
  have hval : ContinuedUP.value p ell σ s (1/scale n a) = outgoingJost p ell (1/scale n a) σ s 0 :=
    (ContinuedUP.value_eq_spatial p ell hell hσ hs0 hd hh).trans
      (RightJost.value_eq_outgoing p ell σ s (1/scale n a))
  have hx : exteriorRayPoint (1/scale n a) 0 σ 0 = ((1/scale n a:ℝ):ℂ) := by simp [exteriorRayPoint]
  have hprime := (spatial_jost_derivative_ray p ell hell hh hσ hs0 hd 0).deriv
  rw [hx] at hprime
  have hfirst : ContinuedUP.first p ell σ s (1/scale n a) = outgoingPrime p ell (1/scale n a) σ s 0 :=
    (ContinuedUP.first_eq_spatial p ell hell hσ hs0 hd hh).trans hprime
  rw [he]
  exact Prod.ext hval.symm (congrArg (fun v : ℂ => v/(-s)) hfirst.symm)

/-- Identification with the frozen ACTUAL Ainc only in the true original
bank overlap. The new whole-disk family is not raw UP on the wrong side. -/
theorem diskA_eq_actual_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {n : ℕ} {a b r B σ : ℝ} {s : ℂ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : |b| ≤ B)
    (hσ : σ=1 ∨ σ=-1) (hR : 8*(width B r+1) ≤ scale n a)
    (hs : s ∈ closedBall (horizonDiskCenter n a b) r)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    diskA p ell hell n a r B σ s = PhysicalIncidence.Ainc p ell hell σ s := by
  have hbig := disk_subset_collar hb hs
  have hn : ‖s+(scale n a:ℂ)‖ ≤ width B r := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hbig
  have hs0 := (ExteriorCollar.collar_disk_frequency_control (width_positive hB hr) hR hn).2.1
  rw [PhysicalIncidence.Ainc_at p ell hell σ s (1/scale n a),PhysicalIncidence.incoming_eq_old_horizon]
  unfold diskA
  rw [collar_overlap p ell hell hr hB hb hσ hR hs hd]
  dsimp only [Prod.fst,Prod.snd,RightJost.horizonValue]
  unfold RWZ.wronskian
  field_simp [hs0]
  ring

end RWZ.PhysicalIncidenceDisk

#print axioms RWZ.PhysicalIncidenceDisk.diskA_analytic
#print axioms RWZ.PhysicalIncidenceDisk.diskA_eq_actual_overlap
