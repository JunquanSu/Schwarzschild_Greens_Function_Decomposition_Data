import RWZ.GeneralASWalkEvaluation
import RWZ.SpecialFrequencyFullKernelAnalytic

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def waeAS (ell : ℕ) : ℂ := -(darbouxGamma (multipoleL ell):ℂ)

theorem wae_as_resonant (ell : ℕ) : waeAS ell= -(removableASIndex ell:ℂ)/2 := by
  have h := removable_as_index_frequency ell
  have hc : (removableASIndex ell:ℂ)=2*(darbouxGamma (multipoleL ell):ℂ) := by exact_mod_cast h
  rw [waeAS, hc]
  ring

theorem wae_as_nonzero (ell : ℕ) (hell : 2≤ell) : waeAS ell≠0 :=
  neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (special_gamma_positive (multipole_L_bound ell hell)).ne')

theorem wae_as_damping (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    (damping (waeAS ell) σ).re=0 := (as_outgoing_as_damping ell hell hσ).1

theorem wae_bank_le_punctured (ell : ℕ) (σ : ℝ) :
    𝓝[rayDampingDomain σ] (waeAS ell)≤𝓝[≠] (waeAS ell) := by
  apply nhdsWithin_mono
  intro s hs he
  subst s
  simp [waeAS,rayDampingDomain,damping,speed,Complex.mul_re] at hs

noncomputable def waeSelectedState (ell : ℕ) (X : ℝ) : RadialState :=
  physicalRadialPropagator (physicalRW (multipoleL ell)) (waeAS ell)
    (horizonExpansionAnchor (physicalRWExpansion (multipoleL ell))) X
    (selectionLocalState (physicalRWCoeff (multipoleL ell)) (removableASIndex ell)
      (horizonExpansionAnchor (physicalRWExpansion (multipoleL ell))))

theorem wae_selected_state (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    waeSelectedState ell X=(chFiniteField (multipoleL ell) (removableASIndex ell) X,
      deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) X) := by
  have hf : (fun Y => (waeSelectedState ell Y).1)=chFiniteField (multipoleL ell) (removableASIndex ell) := by
    funext Y
    rw [waeSelectedState,wae_as_resonant]
    exact (selection_actual_rw_horizon_value (multipole_L_bound ell hell) _
      (removable_as_index_positive ell hell) (removable_as_index_frequency ell) Y).symm
  have hd := (physical_radial_propagator_derivative (physical_rw_continuous (multipoleL ell)) (waeAS ell)
    (horizonExpansionAnchor (physicalRWExpansion (multipoleL ell))) X
    (selectionLocalState (physicalRWCoeff (multipoleL ell)) (removableASIndex ell)
      (horizonExpansionAnchor (physicalRWExpansion (multipoleL ell))))).fst
  change HasDerivAt (fun Y => (waeSelectedState ell Y).1) (waeSelectedState ell X).2 X at hd
  rw [hf] at hd
  exact Prod.ext (congrFun hf X) hd.deriv.symm

theorem wae_incoming_rw_state (ell : ℕ) (hell : 2≤ell) (s : ℂ) (X : ℝ) :
    ((ContinuedUP.incoming .axial ell hell s).value X,
      deriv (ContinuedUP.incoming .axial ell hell s).value X)=
      canonicalHorizonState (physicalRWExpansion (multipoleL ell)) s X := by
  change (canonicalHorizon (physicalRWExpansion (multipoleL ell)) s X,
    deriv (canonicalHorizon (physicalRWExpansion (multipoleL ell)) s) X)=_
  exact Prod.ext rfl (continued_horizon_derivative (physical_rw_continuous (multipoleL ell))
    (physicalRWCoeff (multipoleL ell)) (horizonExpansionAnchor (physicalRWExpansion (multipoleL ell))) s X).deriv

/-- Actual incoming TWO-ROW selected limit for every physical multipole. -/
theorem wae_rw_incoming_state_limit (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    Tendsto (fun s => ((ContinuedUP.incoming .axial ell hell s).value X,
      deriv (ContinuedUP.incoming .axial ell hell s).value X)) (𝓝[≠] (waeAS ell))
      (𝓝 (chFiniteField (multipoleL ell) (removableASIndex ell) X,
        deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) X)) := by
  let d := physicalRWExpansion (multipoleL ell)
  have ht := selection_continued_state_limit d.continuous d.w (removableASIndex ell) d.zero
    (removable_as_index_positive ell hell)
    (miracle_actual_rw_obstruction_zero (multipole_L_bound ell hell) _
      (removable_as_index_positive ell hell) (removable_as_index_frequency ell)).1
    d.C_pos d.R_pos d.bound (horizonExpansionAnchor d)
    (horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)) X
  rw [←wae_as_resonant ell] at ht
  change Tendsto (fun s => canonicalHorizonState d s X) _ (𝓝 (waeSelectedState ell X)) at ht
  rw [wae_selected_state ell hell X] at ht
  simpa only [wae_incoming_rw_state] using ht

theorem wae_up_state_limit (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun s => ContinuedUP.state .axial ell σ s X)
      (𝓝[rayDampingDomain σ] (waeAS ell))
      (𝓝 (asOutgoingReal ell X,deriv (asOutgoingReal ell) X)) := by
  rw [←as_outgoing_actual_global_state ell hell hσ X]
  exact ContinuedUP.state_strict_boundary_limit .axial ell hell hσ (wae_as_nonzero ell hell)
    (by rw [wae_as_damping ell hell hσ]) X

end RWZ
