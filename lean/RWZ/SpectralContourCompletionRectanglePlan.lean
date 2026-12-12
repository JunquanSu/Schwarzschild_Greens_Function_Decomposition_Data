import RWZ.SpectralContourCompletionRectangleRadii

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ExteriorJost ActualFiniteSpectralContour
open scoped Topology

/-- An actual plan on EACH sufficiently large prescribed shifted radius,
with independently requested small origin cutoff. The admissible levels
are derived, not substituted for the explicit R_n in an outer estimate. -/
theorem actual_plan_at_good_radius (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c) :
    ∃ A : ℝ,1≤A ∧ ∀ (n : ℕ),A≤goodRadius n → ∀ (η : ℝ),0<η →
      ∃ P : ContourPlan ell hell c,P.R=goodRadius n ∧ P.ε<η ∧
        P.ε∉PhysicalContourRadii.badLevels ell hell := by
  obtain ⟨a,ha,hgood⟩ := actual_good_rectangle_radii ell hell
  let γ := darbouxGamma (multipoleL ell)
  have hγ : 0<γ := special_gamma_positive (multipole_L_bound ell hell)
  refine ⟨max a (γ+1),ha.trans (le_max_left _ _),?_⟩
  intro n hlarge η hη
  let R := goodRadius n
  have hR : 0<R := good_radius_positive n
  have hRgood : R∉PhysicalContourRadii.badLevels ell hell := hgood n ((le_max_left _ _).trans hlarge)
  have hγR : γ<R := by have hh := (le_max_right a (γ+1)).trans hlarge;linarith
  let d := min η (min c (min R γ))
  have hd : 0<d := lt_min hη (lt_min hc (lt_min hR hγ))
  obtain ⟨ε,hε,hεhalf,hεgood⟩ := PhysicalContourRadii.actual_small_radius ell hell (half_pos hd)
  have hεd : ε<d := hεhalf.trans (half_lt_self hd)
  have hεη : ε<η := hεd.trans_le (min_le_left _ _)
  have hεc : ε<c := hεd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεR : ε<R := hεd.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεγ : ε<γ := hεd.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨F,hF⟩ := actual_finite_exclusion_set ell hell hε R c
  have hins := actual_finite_set_inside ell hell hR hc hRgood hF
  obtain ⟨δ,hδ,hδcap,hmargin⟩ := PhysicalContourGrid.finite_outer_box_margin F.finite_toSet hεR hεc hins
  exact ⟨⟨R,ε,δ,hR,hε,hεR,hεc,hεγ,hγR,hδ,
    hδcap.trans_le (min_le_left _ _),hδcap.trans_le (min_le_right _ _),F,hF,hmargin⟩,rfl,hεη,hεgood⟩

/-- A genuine common outer/origin sequence. Every plan retains its exact
finite pole set including polar AS; its epsilon remains an admissible
level for the separately frozen fine-grid constructor. -/
theorem actual_good_radius_plan_sequence (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c) :
    ∃ (N : ℕ) (P : ℕ→ContourPlan ell hell c),
      (∀ n : ℕ,(P n).R=goodRadius (N+n) ∧ (P n).ε<1/((n:ℝ)+1) ∧
        (P n).ε∉PhysicalContourRadii.badLevels ell hell) ∧
      Tendsto (fun n : ℕ => ((P n).R,(P n).ε)) atTop (atTop ×ˢ 𝓝[>] (0:ℝ)) := by
  classical
  obtain ⟨A,_,hplan⟩ := actual_plan_at_good_radius ell hell c hc
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (good_radius_atTop.eventually_ge_atTop A)
  have hchoice (n : ℕ) : ∃ P : ContourPlan ell hell c,
      P.R=goodRadius (N+n) ∧ P.ε<1/((n:ℝ)+1) ∧ P.ε∉PhysicalContourRadii.badLevels ell hell :=
    hplan (N+n) (hN _ (Nat.le_add_right N n)) _ (by positivity)
  choose P hP using hchoice
  have hindices : Tendsto (fun n : ℕ => N+n) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (Nat.le_add_left n N)
  have hR : Tendsto (fun n : ℕ => (P n).R) atTop atTop :=
    (good_radius_atTop.comp hindices).congr' (Eventually.of_forall (fun n => (hP n).1.symm))
  have hden : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).atTop_add tendsto_const_nhds
  have hsmall : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,one_div] using tendsto_inv_atTop_zero.comp hden
  have he : Tendsto (fun n : ℕ => (P n).ε) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun n => (P n).ε_pos.le))
      (Eventually.of_forall (fun n => (hP n).2.1.le)) hsmall
  have he' : Tendsto (fun n : ℕ => (P n).ε) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inf.2 ⟨he,tendsto_principal.2 (Eventually.of_forall (fun n => (P n).ε_pos))⟩
  exact ⟨N,P,hP,hR.prodMk he'⟩

end RWZ.SpectralContourCompletion
