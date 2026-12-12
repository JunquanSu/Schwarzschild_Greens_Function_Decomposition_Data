import RWZ.PhysicalIncidenceProjectorCompanion

namespace RWZ.PhysicalIncidenceProjector
open Set Filter Metric GreenKernel
open scoped Topology

noncomputable def factor (s : ℂ) : ℂ := 1-Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s)

theorem multiplier_nonzero (s : ℂ) : horizonFloquetMultiplier s ≠ 0 := Complex.exp_ne_zero _

theorem factor_ratio (s : ℂ) :
    1-horizonFloquetMultiplier (-s)/horizonFloquetMultiplier s = factor s := by
  unfold horizonFloquetMultiplier factor
  rw [←Complex.exp_sub]
  congr 2
  ring

/-- The actual gap-free extension at X=-1/R. This is a new analytic
regularized family, not the assigned value of raw canonical H at a pole. -/
noncomputable def hatAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (R : ℝ) (s : ℂ) : RadialState :=
  (-2/(horizonFloquetMultiplier s*(companion p ell hell (1/R) s).2)) •
    (horizonMonodromyOperator p ell (1/R) s (1,0)-
      horizonFloquetMultiplier (-s) • ((1,0):RadialState))

/-- Whole CLOSED disk, including any Matsubara points in it. No
nonresonance, sine clearance, spectral gap or hatted-H conclusion is input. -/
theorem hatAt_analytic_disk (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) :
    AnalyticOnNhd ℂ (hatAt p ell hell R) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hd := disk_domain p ell ha hR hs
  have hP := monodromy_analytic p ell hell (one_div_pos.mpr hd.1)
  have he := (hP.differentiableOn.clm_apply (differentiableOn_const ((1,0):RadialState))).analyticOnNhd
    ExteriorCollar.nonzero_frequency_open
  have hV := companion_analytic p ell hell (1/R) hd.2.2.1
  have hV2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (companion p ell hell (1/R) s)).comp
    (f:=fun t : ℂ => companion p ell hell (1/R) t) hV
  have hmu : AnalyticAt ℂ horizonFloquetMultiplier s := by unfold horizonFloquetMultiplier; fun_prop
  have hnu : AnalyticAt ℂ (fun t => horizonFloquetMultiplier (-t)) s := by
    unfold horizonFloquetMultiplier; fun_prop
  exact (analyticAt_const.div (hmu.mul hV2)
    (mul_ne_zero (multiplier_nonzero s) (companion_second_nonzero p ell hell ha hR hs))).smul
      ((he s hd.2.2.2.1).sub (hnu.smul analyticAt_const))

/-- Exact identification at ordinary nonresonant points only. The
companion at -s lies in genuine UHP and has its actual physical unit rows. -/
theorem hatAt_ordinary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R)
    {s : ℂ} (hs : s ∈ closedBall (-(R:ℂ)) a) (hn : HorizonNonresonant s) :
    hatAt p ell hell R s = factor s • horizonFloquetCanonicalState p ell hell s s (-1/R) := by
  have hd := disk_domain p ell ha hR hs
  have hm := (positive_parameter_nonresonant (-s) (by simpa using neg_pos.mpr hd.2.2.1)).2
  have hh := one_div_pos.mpr hd.1
  have he := horizon_floquet_physical_eigenvectors p ell hell s hd.2.2.2.1 hn hm (1/R) hh
  have hdet : horizonStateDet (horizonFloquetCanonicalState p ell hell s s (-(1/R)))
      (companion p ell hell (1/R) s) = -2 :=
    horizon_floquet_canonical_determinant p ell hell s hd.2.2.2.1 hn hm (-(1/R))
  have hp := e1_regularized (horizonMonodromyOperator p ell (1/R) s)
    (horizonFloquetCanonicalState p ell hell s s (-(1/R))) (companion p ell hell (1/R) s)
    (horizonFloquetMultiplier s) (horizonFloquetMultiplier (-s)) (multiplier_nonzero s)
    (companion_second_nonzero p ell hell ha hR hs) hdet he.2.2.1 he.2.2.2
  rw [factor_ratio] at hp
  simpa only [hatAt,neg_div] using hp

end RWZ.PhysicalIncidenceProjector

#print axioms RWZ.PhysicalIncidenceProjector.hatAt_analytic_disk
#print axioms RWZ.PhysicalIncidenceProjector.hatAt_ordinary
