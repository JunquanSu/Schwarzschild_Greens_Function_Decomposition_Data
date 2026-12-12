import RWZ.ComplexHorizonKernel

namespace RWZ
open Set MeasureTheory Filter
open scoped Topology

noncomputable def complexHorizonTerm (V : ℝ → ℝ) (z : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | n+1 => fun X => ∫ u, complexHorizonKernel z X u*(V u:ℂ)*complexHorizonTerm V z n u

theorem complex_horizon_term_control {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) :
    ∀ n, Continuous (complexHorizonTerm V z n) ∧
      ∀ X, ‖complexHorizonTerm V z n X‖ ≤ (potentialMass V/‖z‖)^n := by
  intro n
  induction n with
  | zero => constructor; exact continuous_const; intro X; simp [complexHorizonTerm]
  | succ n ih =>
    have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
    have hc := complex_horizon_operator_control hz hz0
      (show 0 ≤ (potentialMass V/‖z‖)^n by positivity) hV ih.1 ih.2
    refine ⟨hc.2, fun X => ?_⟩
    apply (hc.1 X).2.trans_eq
    rw [pow_succ]
    ring

noncomputable def complexHorizonEnvelope (V : ℝ → ℝ) (z : ℂ) (X : ℝ) : ℂ :=
  ∑' n, complexHorizonTerm V z n X

theorem complex_horizon_envelope_control {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hsmall : potentialMass V < ‖z‖) :
    Continuous (complexHorizonEnvelope V z) ∧
      ∀ X, ‖complexHorizonEnvelope V z X‖ ≤ (1-potentialMass V/‖z‖)⁻¹ := by
  let r := potentialMass V/‖z‖
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr0 : 0 ≤ r := div_nonneg (integral_nonneg (fun u => abs_nonneg _)) hn.le
  have hr1 : r < 1 := (div_lt_one hn).mpr hsmall
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have hb := fun n => (complex_horizon_term_control hz hz0 hV n).2
  exact ⟨continuous_tsum (fun n => (complex_horizon_term_control hz hz0 hV n).1) hg.summable hb,
    fun X => tsum_of_norm_bounded hg (fun n => hb n X)⟩

theorem complex_horizon_envelope_equation {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hsmall : potentialMass V < ‖z‖) (X : ℝ) :
    complexHorizonEnvelope V z X = 1+∫ u,
      complexHorizonKernel z X u*(V u:ℂ)*complexHorizonEnvelope V z u := by
  let r := potentialMass V/‖z‖
  let F : ℕ → ℝ → ℂ := fun n u => complexHorizonKernel z X u*(V u:ℂ)*complexHorizonTerm V z n u
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hn).mpr hsmall
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).summable
  have hi (n : ℕ) : Integrable (F n) :=
    ((complex_horizon_operator_control hz hz0 (show 0 ≤ r^n by positivity) hV
      (complex_horizon_term_control hz hz0 hV n).1
      (complex_horizon_term_control hz hz0 hV n).2).1 X).1
  have hb (n : ℕ) : (∫ u, ‖F n u‖) ≤ r^(n+1) := by
    have hmajor : Integrable (fun u => (r^n/‖z‖)*|V u|) := hV.abs.const_mul _
    calc
      _ ≤ ∫ u, (r^n/‖z‖)*|V u| := by
        apply integral_mono (hi n).norm hmajor
        intro u
        dsimp [F]
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
        calc
          _ ≤ ((1/‖z‖)*|V u|)*r^n := mul_le_mul
            (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hz hz0 X u) (abs_nonneg _))
            ((complex_horizon_term_control hz hz0 hV n).2 u) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ = (r^n/‖z‖)*potentialMass V := integral_const_mul _ _
      _ = r^(n+1) := by dsimp [r]; rw [pow_succ]; ring
  have hs : Summable (fun n => ∫ u, ‖F n u‖) := Summable.of_nonneg_of_le
    (fun n => integral_nonneg (fun u => norm_nonneg _)) hb ((summable_nat_add_iff 1).mpr hg)
  have hswap := integral_tsum_of_summable_integral_norm hi hs
  have hseries : Summable (fun n => complexHorizonTerm V z n X) :=
    Summable.of_norm_bounded _ hg (fun n => (complex_horizon_term_control hz hz0 hV n).2 X)
  unfold complexHorizonEnvelope
  rw [hseries.tsum_eq_zero_add]
  change 1+(∑' n, ∫ u, F n u) = _
  rw [hswap]
  simp only [F,tsum_mul_left]

theorem complex_horizon_envelope_equation_Iic {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hsmall : potentialMass V < ‖z‖) (X : ℝ) :
    complexHorizonEnvelope V z X = 1+(1/(2*z))*∫ u in Iic X,
      (1-Complex.exp (-2*z*(X-u : ℝ)))*(V u:ℂ)*complexHorizonEnvelope V z u := by
  rw [complex_horizon_envelope_equation hz hz0 hV hsmall X]
  congr 1
  have hs : (∫ u in Iic X, complexHorizonKernel z X u*(V u:ℂ)*complexHorizonEnvelope V z u) =
      ∫ u, complexHorizonKernel z X u*(V u:ℂ)*complexHorizonEnvelope V z u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [complex_horizon_kernel_right z (le_of_lt (lt_of_not_ge hu))]
      ring)
  rw [←hs,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  rw [complex_horizon_kernel_left z hu]
  ring

theorem complex_horizon_envelope_atBot {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hsmall : potentialMass V < ‖z‖) :
    Tendsto (complexHorizonEnvelope V z) atBot (𝓝 1) := by
  let A := (1-potentialMass V/‖z‖)⁻¹
  let F : ℝ → ℝ → ℂ := fun X u => complexHorizonKernel z X u*(V u:ℂ)*complexHorizonEnvelope V z u
  have hc := complex_horizon_envelope_control hz hz0 hV hsmall
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hA : 0 ≤ A := inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt ((div_lt_one hn).mpr hsmall)))
  have hm (X : ℝ) : AEStronglyMeasurable (F X) :=
    (((complex_horizon_kernel_continuous_right z X).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable)).mul hc.1.aestronglyMeasurable)
  have hb (X u : ℝ) : ‖F X u‖ ≤ (A/‖z‖)*|V u| := by
    dsimp [F]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ ((1/‖z‖)*|V u|)*A := mul_le_mul
        (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hz hz0 X u) (abs_nonneg _))
        (hc.2 u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hl (u : ℝ) : Tendsto (fun X => F X u) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot u] with X hX
    dsimp [F]
    rw [complex_horizon_kernel_right z hX]
    ring
  have hI := tendsto_integral_filter_of_dominated_convergence (fun u => (A/‖z‖)*|V u|)
    (Eventually.of_forall hm) (Eventually.of_forall (fun X => Eventually.of_forall (hb X)))
    (hV.abs.const_mul _) (Eventually.of_forall hl)
  simp only [integral_zero] at hI
  have ht := hI.const_add (1:ℂ)
  simp only [add_zero] at ht
  exact ht.congr' (Eventually.of_forall (fun X => (complex_horizon_envelope_equation hz hz0 hV hsmall X).symm))

noncomputable def complexHorizonIN (V : ℝ → ℝ) (z : ℂ) (X : ℝ) : ℂ :=
  Complex.exp (z*(X:ℂ))*complexHorizonEnvelope V z X

theorem complex_horizon_in_unit_boundary {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hsmall : potentialMass V < ‖z‖) :
    Tendsto (fun X => complexHorizonIN V z X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1) := by
  have he : (fun X => complexHorizonIN V z X/Complex.exp (z*(X:ℂ))) = complexHorizonEnvelope V z := by
    funext X
    unfold complexHorizonIN
    field_simp
  rw [he]
  exact complex_horizon_envelope_atBot hz hz0 hV hsmall

theorem physical_complex_horizon_equation_unit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (z : ℂ) (hz : 0 < z.re) (hsmall : potentialMass (physicalPotential p ell) < ‖z‖) :
    (∀ X, complexHorizonEnvelope (physicalPotential p ell) z X = 1+(1/(2*z))*∫ u in Iic X,
      (1-Complex.exp (-2*z*(X-u : ℝ)))*(physicalPotential p ell u:ℂ)*complexHorizonEnvelope (physicalPotential p ell) z u) ∧
    Tendsto (fun X => complexHorizonIN (physicalPotential p ell) z X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi := (physical_potential_properties p ell hell).2.1
  exact ⟨complex_horizon_envelope_equation_Iic hz.le hz0 hi hsmall,
    complex_horizon_in_unit_boundary hz.le hz0 hi hsmall⟩
end RWZ
