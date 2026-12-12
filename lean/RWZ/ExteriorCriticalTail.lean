import RWZ.ExteriorCriticalTailLocal

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem exterior_critical_tail_actual_bound (ell : ℕ) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ h y : ℝ, 0 < h → h ≤ b → Real.pi < y →
      ‖exteriorPotential .axial ell (exteriorCriticalTailPoint h y)‖ ≤ K/(y-Real.pi)^2 := by
  obtain ⟨ε,hε,hlocal⟩ := exterior_critical_tail_actual_local
  let b := min (ε/4) (1/4)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hbε : 2*b < ε := by have := min_le_left (ε/4) (1/4:ℝ); dsimp [b]; linarith
  let K := max (exteriorCriticalTailLocalConstant ell)
    (exteriorCriticalTailRadialConstant (multipoleL ell) b)
  have hK : 0 < K := lt_of_lt_of_le (exterior_critical_tail_local_constant_positive ell) (le_max_left _ _)
  refine ⟨b,K,hb,hK,?_⟩
  intro h y hh hhb hy
  let X := exteriorCriticalTailPoint h y
  let a := y-Real.pi
  have ha : 0 < a := sub_pos.mpr hy
  have hX : 0 < X.re := by simpa only [X,exterior_critical_tail_point_re] using hh
  have haW : a ≤ ‖X-criticalExteriorDomainPoint‖ := by
    have hi := Complex.im_le_norm (X-criticalExteriorDomainPoint)
    simpa only [X,a,Complex.sub_im,exterior_critical_tail_point_im,
      criticalExteriorDomainPoint,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero] using hi
  by_cases hab : a < b
  · have hnear : ‖X-criticalExteriorDomainPoint‖ < ε :=
      (exterior_critical_tail_distance hh.le hy.le).trans_lt (by change h+a < ε; linarith)
    have hloc := hlocal X hX hnear ell
    apply hloc.trans
    have hC := (exterior_critical_tail_local_constant_positive ell).le
    calc
      _ ≤ exteriorCriticalTailLocalConstant ell/a^2 :=
        div_le_div_of_nonneg_left hC (sq_pos_of_pos ha) (by nlinarith only [ha,haW])
      _ ≤ K/a^2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hρ : a ≤ ‖exteriorComplexRho X‖ := by
      simpa only [X,a,exterior_critical_tail_point_im] using exterior_critical_tail_rho_lower hX
    have hbr : b ≤ ‖exteriorComplexRho X‖ := (le_of_not_gt hab).trans hρ
    have hrad := exterior_critical_tail_radial_bound (multipoleL ell) hb hbr
    have hQ : exteriorPotential .axial ell X =
        complexRWPotential (multipoleL ell) (exteriorComplexRho X) := by
      simp only [exteriorPotential,exteriorRadialQ,exterior_analytic_rho_right X hX]
    change ‖exteriorPotential .axial ell X‖ ≤ K/a^2
    rw [hQ]
    apply hrad.trans
    calc
      _ ≤ exteriorCriticalTailRadialConstant (multipoleL ell) b/a^2 :=
        div_le_div_of_nonneg_left (exterior_critical_tail_radial_constant_pos _ hb).le
          (sq_pos_of_pos ha) (by nlinarith only [ha,hρ])
      _ ≤ K/a^2 := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

noncomputable def exteriorCriticalTailDensity (ell : ℕ) (h u : ℝ) : ℝ :=
  ‖exteriorPotential .axial ell (exteriorCriticalTailPoint h (Real.pi+u))‖

theorem exterior_critical_tail_density_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) : Continuous (exteriorCriticalTailDensity ell h) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hX : exteriorCriticalTailPoint h (Real.pi+u) ∈ exteriorAnalyticDomain := by
    left
    simpa only [exteriorRightHalfPlane,Set.mem_setOf_eq,exterior_critical_tail_point_re] using hh
  have hpath : ContinuousAt (fun v : ℝ => exteriorCriticalTailPoint h (Real.pi+v)) u := by
    unfold exteriorCriticalTailPoint
    fun_prop
  change ContinuousAt (fun v : ℝ =>
    ‖exteriorPotential .axial ell (exteriorCriticalTailPoint h (Real.pi+v))‖) u
  have houter : ContinuousAt (exteriorPotential .axial ell) (exteriorCriticalTailPoint h (Real.pi+u)) :=
    (exterior_potential_analytic .axial ell hell _ hX).continuousAt
  exact (ContinuousAt.comp (f:=fun v : ℝ => exteriorCriticalTailPoint h (Real.pi+v)) houter hpath).norm

/-- Actual upper vertical mass after the first critical point. The gap
variable u=y-pi is explicit; no periodic image of the inverse is used. -/
theorem exterior_critical_tail_actual_integral (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ h δ : ℝ, 0 < h → h ≤ b → 0 < δ →
      IntegrableOn (exteriorCriticalTailDensity ell h) (Ioi δ) ∧
        (∫ u in Ioi δ, exteriorCriticalTailDensity ell h u) ≤ K/δ := by
  obtain ⟨b,K,hb,hK,hbound⟩ := exterior_critical_tail_actual_bound ell
  refine ⟨b,K,hb,hK,?_⟩
  intro h δ hh hhb hδ
  apply exterior_tail_integral_majorized hδ
    (exterior_critical_tail_density_continuous ell hell hh).continuousOn
    (fun _ _ => norm_nonneg _)
  intro u hu
  simpa only [exteriorCriticalTailDensity,add_sub_cancel_left] using
    hbound h (Real.pi+u) hh hhb (by
      change δ < u at hu
      linarith only [hu,hδ])

end RWZ
