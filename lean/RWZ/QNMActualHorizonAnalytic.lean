import RWZ.QNMActualHorizonNegative

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter Metric
open scoped Topology

/-- FIXED spatial observer and FIXED anchor R, whole frequency disk. -/
theorem actual_normalized_analytic (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s=>normalizedState ell hell R s X) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hh := PhysicalIncidenceProjector.hatState_analytic_disk .axial ell hell ha hR X s hs
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (state ell hell R s X)).comp_of_eq hh rfl
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (state ell hell R s X)).comp_of_eq hh rfl
  exact h1.prod (h2.div analyticAt_id
    (PhysicalIncidenceProjector.disk_domain .axial ell ha hR hs).2.2.2.1)

theorem actual_positive_analytic (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s=>positiveWeighted ell hell R s X) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have he : AnalyticAt ℂ (fun s : ℂ=>Complex.exp (s*(X:ℂ))) s := by fun_prop
  exact he.smul (actual_normalized_analytic ell hell ha hR X s hs)

theorem actual_negative_analytic (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s=>negativeWeighted ell hell R s X) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have he : AnalyticAt ℂ (fun s : ℂ=>Complex.exp (-s*(X:ℂ))) s := by fun_prop
  exact he.smul (actual_normalized_analytic ell hell ha hR X s hs)

/-- Exact ordinary canonical identification only off the horizon lattice.
The rate theorems themselves never require this condition or divide factor. -/
theorem actual_normalized_ordinary (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈closedBall (-(R:ℂ)) a) (hn : HorizonNonresonant s) (X : ℝ) :
    normalizedState ell hell R s X=PhysicalIncidenceProjector.factor s •
      (canonicalHorizon (horizonArcExpansion .axial ell hell) s X,
        deriv (canonicalHorizon (horizonArcExpansion .axial ell hell) s) X/s) := by
  have hh := PhysicalIncidenceProjector.hatState_ordinary .axial ell hell ha hR hs hn X
  unfold normalizedState state
  rw [hh]
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,mul_div_assoc]

/-- The exact regularizer is the incoming target, including lattice zeros. -/
theorem target_factor (s : ℂ) : incomingTarget s=PhysicalIncidenceProjector.factor s := by
  unfold incomingTarget horizonPeriodLeadingMu PhysicalIncidenceProjector.factor
  rw [←Complex.exp_neg,pow_two,←Complex.exp_add]
  congr 2
  ring

end RWZ.QNMActualHorizon
