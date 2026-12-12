import RWZ.SpectralContourRefinementGeometry

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- The actual admissible origin level is retained rather than forgotten.
It avoids BOTH Cartesian projections of every actual possible singularity. -/
theorem actual_good_plan_exists (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c)
    (M η : ℝ) (hη : 0<η) : ∃ P : ContourPlan ell hell c,
    M<P.R ∧ P.ε<η ∧ P.ε∉PhysicalContourRadii.badLevels ell hell := by
  have hγ : 0<darbouxGamma (multipoleL ell) := special_gamma_positive (multipole_L_bound ell hell)
  let A := max M (max (c+1) (darbouxGamma (multipoleL ell)+1))
  obtain ⟨R,hR,ha,_,hgood⟩ := PhysicalContourRadii.actual_large_radius ell hell A
  have hMR : M<R := (le_max_left _ _).trans_lt ha
  have hγR : darbouxGamma (multipoleL ell)<R := by
    have h := (le_max_right M (max (c+1) (darbouxGamma (multipoleL ell)+1))).trans_lt ha
    have hg := le_max_right (c+1) (darbouxGamma (multipoleL ell)+1)
    linarith
  let cap := min η (min c (min R (darbouxGamma (multipoleL ell))))/2
  have hcap : 0<cap := half_pos (lt_min hη (lt_min hc (lt_min hR hγ)))
  obtain ⟨ε,hε,hεcap,hεgood⟩ := PhysicalContourRadii.actual_small_radius ell hell hcap
  have hm : 0<min η (min c (min R (darbouxGamma (multipoleL ell)))) := by
    exact lt_min hη (lt_min hc (lt_min hR hγ))
  have he : ε<min η (min c (min R (darbouxGamma (multipoleL ell)))) :=
    hεcap.trans (half_lt_self hm)
  have heη : ε<η := he.trans_le (min_le_left _ _)
  have hec : ε<c := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heR : ε<R := he.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heγ : ε<darbouxGamma (multipoleL ell) :=
    he.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨F,hF⟩ := actual_finite_exclusion_set ell hell hε R c
  have hins := actual_finite_set_inside ell hell hR hc hgood hF
  obtain ⟨δ,hδ,hδcap,hmargin⟩ := PhysicalContourGrid.finite_outer_box_margin F.finite_toSet heR hec hins
  refine ⟨⟨R,ε,δ,hR,hε,heR,hec,heγ,hγR,hδ,
    hδcap.trans_le (min_le_left _ _),hδcap.trans_le (min_le_right _ _),F,hF,hmargin⟩,
    hMR,heη,hεgood⟩

noncomputable def boxRadius (z : ℂ) : ℝ := max |z.re| |z.im|
noncomputable def boxDistance (z w : ℂ) : ℝ := max |z.re-w.re| |z.im-w.im|

theorem actual_finite_origin_gap {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (hgood : P.ε∉PhysicalContourRadii.badLevels ell hell)
    {k : ℂ} (hk : k∈P.F) : P.ε<boxRadius k := by
  have hp := (P.exact_set k).mp hk
  have hlev := (PhysicalContourRadii.actual_good_properties ell hell hgood).2 k
    (all_possible_in_radii ell hell hp.2.2)
  by_contra hn
  have hb : boxRadius k≤P.ε := le_of_not_gt hn
  have hr : |k.re|<P.ε := lt_of_le_of_ne ((le_max_left _ _).trans hb) hlev.2.2.1
  have hi : |k.im|<P.ε := lt_of_le_of_ne ((le_max_right _ _).trans hb) hlev.2.2.2
  exact hp.2.1 ⟨hr,hi⟩

theorem box_distance_pos {z w : ℂ} (hne : z≠w) : 0<boxDistance z w := by
  by_cases hr : z.re=w.re
  · have hi : z.im≠w.im := fun hi => hne (Complex.ext hr hi)
    exact (abs_pos.mpr (sub_ne_zero.mpr hi)).trans_le (le_max_right _ _)
  · exact (abs_pos.mpr (sub_ne_zero.mpr hr)).trans_le (le_max_left _ _)

end RWZ.SpectralContourRefinement
