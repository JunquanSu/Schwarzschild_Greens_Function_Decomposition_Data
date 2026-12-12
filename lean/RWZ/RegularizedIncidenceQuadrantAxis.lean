import RWZ.RegularizedIncidenceQuadrantAxisClosed
import RWZ.RegularizedIncidenceQuadrantBoundary

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric Complex Real ExteriorJost PhysicalIncidenceProjector
open scoped Topology

theorem positive_real_exponential_rate {R : ℝ} (hR : 1 ≤ R) :
    Real.exp (-4*Real.pi*R) ≤ 1/R := by
  have hp : 0 < R := by linarith
  have hb : R ≤ Real.exp (4*Real.pi*R) := by
    apply (show R ≤ 4*Real.pi*R+1 by nlinarith [Real.two_le_pi]).trans
    exact Real.add_one_le_exp _
  rw [show -4*Real.pi*R= -(4*Real.pi*R) by ring,Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le hp hb

/-- Actual positive-real-k-axis error from both actual Volterra columns
and their exact Wronskian; no physical error or continuity premise. -/
theorem actual_positive_real_axis_rate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ‖value p ell hell (R:ℂ)-1‖ ≤ C/R := by
  obtain ⟨C,hC,hb⟩ := axis_actual_closed_incidence_error p ell hell
  refine ⟨2*C+1,by positivity,?_⟩
  intro R hR
  have hp : 0 < R := by linarith
  let s : ℂ := -I*(R:ℂ)
  have hsre : s.re=0 := by simp [s,Complex.mul_re]
  have hsn : ‖s‖=R := by simp [s,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have hd : 0 ≤ (damping s 1).re := by rw [damping_plus]; simp [s,Complex.mul_im]; linarith
  have hA := hb 1 (Or.inl rfl) s (by rw [hsre]) (by rwa [hsn]) hd
  rw [hsn] at hA
  have hf : ‖factor s‖ ≤ 2 := factor_norm_le_two (by simp [s,Complex.mul_im]; linarith)
  let e : ℂ := Complex.exp (-(4*Real.pi:ℂ)*(R:ℂ))
  have he : ‖e‖ ≤ 1/R := by
    rw [show ‖e‖=Real.exp (-4*Real.pi*R) by simp [e,Complex.norm_exp,Complex.mul_re]]
    exact positive_real_exponential_rate hR
  have hfactor : factor s=1-e := by
    unfold factor
    dsimp [s,e]
    congr 2
    ring_nf
    simp only [I_sq]
    ring
  rw [value_eq_actual p ell hell (by simpa using hp)]
  change ‖(1-e)*PhysicalIncidence.Ainc p ell hell 1 s-1‖ ≤ _
  have hid : (1-e)*PhysicalIncidence.Ainc p ell hell 1 s-1=
      factor s*(PhysicalIncidence.Ainc p ell hell 1 s-1)-e := by rw [hfactor]; ring
  rw [hid]
  calc
    _ ≤ ‖factor s*(PhysicalIncidence.Ainc p ell hell 1 s-1)‖+‖e‖ := norm_sub_le _ _
    _ = ‖factor s‖*‖PhysicalIncidence.Ainc p ell hell 1 s-1‖+‖e‖ := by rw [norm_mul]
    _ ≤ 2*(C/R)+1/R := add_le_add (mul_le_mul hf hA (norm_nonneg _) (by norm_num)) he
    _ = _ := by ring

noncomputable def error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (k : ℂ) : ℂ :=
  value p ell hell k-incidenceModel k

/-- The positive real boundary estimate in exactly the model-error
normalization required by MAIN's quadrant harmonic comparison. -/
theorem actual_positive_real_model_rate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ‖error p ell hell (R:ℂ)‖ ≤ C/R := by
  obtain ⟨C,hC,hb⟩ := actual_positive_real_axis_rate p ell hell
  refine ⟨C+3,by positivity,?_⟩
  intro R hR
  have he : ‖Complex.exp (-(4*Real.pi:ℂ)*(R:ℂ))‖ ≤ 1/R := by
    rw [Complex.norm_exp]
    simpa [Complex.mul_re] using positive_real_exponential_rate hR
  have hid : error p ell hell (R:ℂ)=(value p ell hell (R:ℂ)-1)-
      3*Complex.exp (-(4*Real.pi:ℂ)*(R:ℂ)) := by unfold error incidenceModel; ring
  rw [hid]
  calc
    _ ≤ ‖value p ell hell (R:ℂ)-1‖+‖3*Complex.exp (-(4*Real.pi:ℂ)*(R:ℂ))‖ := norm_sub_le _ _
    _ = ‖value p ell hell (R:ℂ)-1‖+3*‖Complex.exp (-(4*Real.pi:ℂ)*(R:ℂ))‖ := by rw [norm_mul]; norm_num
    _ ≤ C/R+3*(1/R) := add_le_add (hb R hR) (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by ring

end RWZ.RegularizedIncidenceQuadrant
