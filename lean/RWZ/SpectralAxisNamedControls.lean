import RWZ.SpectralAxisNamedPhysical

namespace RWZ.SpectralAxisNamed.Controls
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology

theorem scalar_radius_threshold {h d : ℝ} (hh : h<d/3) : 3*h<d := by linarith

theorem direct_step_threshold_not_enough : (1/10:ℝ)<1/4 ∧ ¬3*(1/10:ℝ)<1/4 := by norm_num

theorem correct_negative_horizontal_scalar : (∫_r in (0:ℝ)..2,(1:ℂ))=2 := by simp

theorem wrong_negative_horizontal_sign_rejected : (∫_r in (0:ℝ)..2,(1:ℂ))≠ -2 := by
  rw [correct_negative_horizontal_scalar]
  norm_num

theorem actual_named_frequency_window (p : Parity) (T X Y : ℝ) :
    ∃β : ℂ,∃δ : ℝ,0<δ ∧ β=0 := by
  obtain ⟨β,δ,hδ,hAS,hn,hrest⟩ := actual_named_axis_restoration p 2 (by decide) (v:=1/4) (by norm_num) T X Y
  refine ⟨β,δ,hδ,hn ?_⟩
  norm_num [darbouxGamma,multipoleL]

/-- The adaptive geometry constructor is nonempty at every positive
requested mesh scale; the analytic threshold needs no manual choice. -/
theorem actual_physical_mesh_nonempty {δ : ℝ} (hδ : 0<δ) :
    ∃ (P : ContourPlan 2 (by decide) 1) (Q : Refinement P δ),10<P.R ∧ Q.h<δ := by
  obtain ⟨P,Q,hR,hε⟩ := actual_refinement_exists 2 (by decide) 1 (by norm_num) 10 δ hδ
  exact ⟨P,Q,hR,Q.h_lt⟩

end RWZ.SpectralAxisNamed.Controls
