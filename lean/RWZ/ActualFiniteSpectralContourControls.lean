import RWZ.ActualFiniteSpectralContourLoops

namespace RWZ.ActualFiniteSpectralContour.Controls
open Set Filter Metric Complex MeasureTheory Finset
open scoped Topology BigOperators

/-- Discrete oriented-edge calibration, not a physical kernel. -/
noncomputable def modelH (i j : ℕ) : ℂ := ((i:ℂ)+1)*((j:ℂ)+2)
noncomputable def modelV (i j : ℕ) : ℂ := (i:ℂ)^2+(j:ℂ)
noncomputable def modelA (i j : ℕ) : ℂ := if i=1 ∧ j=1 then 0 else 1

theorem known_CCW_hole : exclusionBoundary modelH modelV modelA I 2 2= -2+3*I := by
  norm_num [exclusionBoundary,modelH,modelV,modelA,Finset.sum_range_succ]
  ring

theorem known_mirrored_hole : exclusionBoundary modelH modelV modelA (-I) 2 2= -2-3*I := by
  norm_num [exclusionBoundary,modelH,modelV,modelA,Finset.sum_range_succ]
  ring

theorem known_source_normalization : (2*Real.pi:ℂ)*(1/(2*Real.pi:ℂ))=1 := by
  have hn : (2*Real.pi:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [one_div,mul_inv_cancel₀ hn]

theorem known_frequency_line : -I*((2:ℂ)+I)=1-2*I := by
  have h := bromwich_frequency 1 2
  norm_num [RetardedInverse.lineS] at h
  convert h using 1 <;> ring

theorem known_NIA_coordinate (ν : ℝ) : -I*(-I*(ν:ℂ))= -(ν:ℂ) := by
  rw [←mul_assoc]
  simp

theorem known_origin_deleted (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) :
    axisWeight ell hell P 2=0 := by
  rcases mesh_weight_binary P.F P.ε 1 (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) 0 2 with hw|hw
  · exact hw
  · have h := retained_axis_separation ell hell P (by norm_num : 2<5) hw
    norm_num [yGrid] at h
    linarith [P.ε_pos]

theorem known_actual_AS_nonempty (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) :
    P.F.Nonempty := ⟨_,actual_AS_in_finite_set ell hell P⟩

/-- Genuine actual physical instantiation, with no provided W/analytic
or Cauchy/matching premise: the all-source BOTH-parity lower-slit identity. -/
theorem known_actual_ell2 :
    ∃ P : ContourPlan 2 (by norm_num) 1, 0<P.R ∧ ∀ (p : Parity) (T X Y : ℝ),
      (2*Real.pi:ℂ)*finiteBromwich p 2 (by norm_num) 1 (by norm_num) P.R T X Y+
        outerBoundary 2 (by norm_num) P p T X Y+excludedLoops 2 (by norm_num) P p T X Y+
        I*remainingCut 2 (by norm_num) P p T X Y=0 :=
  actual_finite_spectral_identity 2 (by norm_num) 1 (by norm_num) 0

end RWZ.ActualFiniteSpectralContour.Controls
