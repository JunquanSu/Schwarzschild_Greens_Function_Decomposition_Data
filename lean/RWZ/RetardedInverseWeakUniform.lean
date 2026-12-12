import RWZ.RetardedInverseControls
import RWZ.RetardedInverseWeakFrequency

/-! Actual global spatially uniform Bromwich majorants. Finite-band
bounds use the actual Volterra envelopes and actual nonzero W, not an
assumed joint kernel continuity or operator bound. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory GreenKernel RetardedInverse
open scoped Topology

noncomputable def lineW (p : Parity) (ell : ℕ) (c ξ : ℝ) : ℂ :=
  RWZ.wronskian (complexHorizonIN (physicalPotential p ell) (lineS c ξ) 0)
    (deriv (complexHorizonIN (physicalPotential p ell) (lineS c ξ)) 0)
    (complexHorizonIN (reflectedPotential (physicalPotential p ell)) (lineS c ξ) (-0))
    (deriv (fun Z => complexHorizonIN (reflectedPotential (physicalPotential p ell)) (lineS c ξ) (-Z)) 0)

theorem lineW_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (ξ : ℝ) : lineW p ell c ξ ≠ 0 :=
  Volt.Hol.wronskian_nonzero (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
    (fun X => ((physical_potential_properties p ell hell).2.2 X).le)
    (by simpa only [lineS_re] using hc)

theorem lineW_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) : Continuous (lineW p ell c) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  exact ((Volt.Hol.wronskian_analytic (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1 0 (lineS c ξ)
    (by change 0<(lineS c ξ).re;simpa only [lineS_re] using hc)).continuousAt).comp
      (lineS_continuous c).continuousAt

/-- Both actual Volterra envelopes give a spatially UNIFORM numerator bound. -/
theorem numerator_uniform {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} {c : ℝ} (hc : 0<c) (hsc : s.re=c) (X Y : ℝ) :
    ‖complexHorizonIN V s (min X Y) *
      complexHorizonIN (reflectedPotential V) s (-(max X Y))‖ ≤
      Real.exp (2*potentialMass V/c) := by
  have hs : 0<s.re := hsc.symm ▸ hc
  have hs0 : s≠0 := by intro he;simp [he] at hs
  have hcn : c≤‖s‖ := hsc ▸ Complex.re_le_norm s
  let E := Real.exp (potentialMass V/c)
  have hH := Volt.Hol.envelope_compact_bound hVi hVc hs.le hs0 hc hcn (min X Y)
  have hU := Volt.Hol.envelope_compact_bound (reflectedPotential_integrable hVi)
    (hVc.comp continuous_neg) hs.le hs0 hc hcn (-(max X Y))
  rw [reflectedPotential_mass] at hU
  have hphase : Real.exp ((s*((min X Y:ℝ):ℂ)).re) *
      Real.exp ((s*((-(max X Y):ℝ):ℂ)).re) ≤ 1 := by
    rw [←Real.exp_add,Real.exp_le_one_iff]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hsc]
    have hm : min X Y ≤ max X Y := min_le_max
    nlinarith
  calc
    _ = (Real.exp ((s*((min X Y:ℝ):ℂ)).re) *
        Real.exp ((s*((-(max X Y):ℝ):ℂ)).re)) *
        (‖complexHorizonEnvelope V s (min X Y)‖ *
          ‖complexHorizonEnvelope (reflectedPotential V) s (-(max X Y))‖) := by
      simp only [complexHorizonIN,norm_mul,Complex.norm_exp]
      ring
    _ ≤ 1*(E*E) := mul_le_mul hphase
      (mul_le_mul hH hU (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by rw [one_mul];dsimp [E];rw [←Real.exp_add];congr 1;ring

/-- Actual line kernel bound, uniform over ALL spatial source/observer positions. -/
theorem actual_line_kernel_uniform (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (ξ X Y : ℝ) :
    ‖lineKernel p ell hell c hc ξ X Y‖ ≤
      Real.exp (2*potentialMass (physicalPotential p ell)/c) * ‖(lineW p ell c ξ)⁻¹‖ := by
  change ‖_ / lineW p ell c ξ‖ ≤ _
  rw [div_eq_mul_inv,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (numerator_uniform (physical_potential_properties p ell hell).2.1
      (physical_potential_properties p ell hell).1 hc (lineS_re c ξ) X Y) (norm_nonneg _)

theorem free_line_uniform (c : ℝ) (hc : 0<c) (ξ X Y : ℝ) :
    ‖freeKernel (Complex.I*lineS c ξ) X Y‖ ≤ 1/(2*c) := by
  rw [free_kernel_norm]
  simp only [Complex.I_mul_im,lineS_re,norm_mul,Complex.norm_I,one_mul]
  have hn : c≤‖lineS c ξ‖ := by simpa only [lineS_re] using Complex.re_le_norm (lineS c ξ)
  have he : Real.exp (-c*|X-Y|) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))
  exact div_le_div₀ (by norm_num : (0:ℝ)≤1) he (by positivity) (by linarith)

/-- Derived finite-band bound, independent even of the spatial compact set. -/
theorem actual_remainder_finite_band (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (a : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ ξ ∈ Icc (-a) a, ∀ X Y : ℝ,
      ‖lineRemainder p ell hell c hc X Y ξ‖ ≤ B := by
  have hw : Continuous (fun ξ => ‖(lineW p ell c ξ)⁻¹‖) :=
    ((lineW_continuous p ell hell c hc).inv₀ (lineW_nonzero p ell hell c hc)).norm
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-a) a)).bddAbove_image hw.continuousOn
  let E := Real.exp (2*potentialMass (physicalPotential p ell)/c)
  let B := E*max M 0 + 1/(2*c) + 1
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro ξ hξ X Y
  calc
    _ ≤ ‖lineKernel p ell hell c hc ξ X Y‖ + ‖freeKernel (Complex.I*lineS c ξ) X Y‖ := norm_sub_le _ _
    _ ≤ E*max M 0 + 1/(2*c) := add_le_add
      ((actual_line_kernel_uniform p ell hell c hc ξ X Y).trans
        (mul_le_mul_of_nonneg_left ((hM ⟨ξ,hξ,rfl⟩).trans (le_max_left _ _)) (Real.exp_pos _).le))
      (free_line_uniform c hc ξ X Y)
    _ ≤ B := by dsimp [B];linarith

/-- Actual global product-Fubini majorant; no desired uniform bound is a premise. -/
theorem actual_remainder_uniform_majorant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) :
    ∃ B : ℝ, 0<B ∧ ∀ ξ X Y : ℝ,
      ‖lineRemainder p ell hell c hc X Y ξ‖ ≤ B/(1+ξ^2) := by
  let Q := potentialMass (physicalPotential p ell)
  have hQ : 0≤Q := integral_nonneg (fun X => abs_nonneg _)
  let a := Q+1
  have ha : 1≤a := by dsimp [a];linarith
  obtain ⟨M,hM,hb⟩ := actual_remainder_finite_band p ell hell c hc a
  let B := max (M*(1+a^2)) (max Q 1)
  have hBM := le_max_left (M*(1+a^2)) (max Q 1)
  have hBQ : Q≤B := (le_max_left _ _).trans (le_max_right _ _)
  have hB1 : 1≤B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,by linarith,?_⟩
  intro ξ X Y
  have hd : 0<1+ξ^2 := by positivity
  by_cases hξ : |ξ|≤a
  · apply (le_div_iff₀ hd).mpr
    have hband := hb ξ (abs_le.mp hξ) X Y
    have hsq : ξ^2≤a^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hξ) (show 0≤a+|ξ| by linarith [abs_nonneg ξ])
      nlinarith [sq_abs ξ]
    exact (mul_le_mul hband (by linarith : 1+ξ^2≤1+a^2) hd.le hM.le).trans hBM
  · have hlarge : a≤|ξ| := (lt_of_not_ge hξ).le
    have habs : 1≤|ξ| := ha.trans hlarge
    have hsq : 1≤ξ^2 := by nlinarith [sq_abs ξ,sq_nonneg (|ξ|-1)]
    calc
      _ ≤ (Q/2)/(c^2+ξ^2) := actual_line_remainder_bound p ell hell c hc X Y ξ hlarge
      _ ≤ Q/(1+ξ^2) := by
        apply (div_le_div_iff₀ (by positivity : 0<c^2+ξ^2) hd).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hsq hQ,mul_nonneg hQ (sq_nonneg c)]
      _ ≤ _ := div_le_div_of_nonneg_right hBQ hd.le

/-- Coarse actual line bound, uniform over all frequency and spatial positions. -/
theorem actual_kernel_global_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) :
    ∃ D : ℝ, 0<D ∧ ∀ ξ X Y : ℝ, ‖lineKernel p ell hell c hc ξ X Y‖≤D := by
  obtain ⟨B,hB,hb⟩ := actual_remainder_uniform_majorant p ell hell c hc
  refine ⟨B+1/(2*c),by positivity,?_⟩
  intro ξ X Y
  have he : lineKernel p ell hell c hc ξ X Y = lineRemainder p ell hell c hc X Y ξ +
      freeKernel (Complex.I*lineS c ξ) X Y := by unfold lineRemainder;ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((hb ξ X Y).trans
    (div_le_self hB.le (by nlinarith [sq_nonneg ξ]))) (free_line_uniform c hc ξ X Y))


end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.actual_remainder_uniform_majorant
