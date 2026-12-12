import RWZ.RegularizedIncidenceQuadrantAlgebra
import RWZ.ExteriorJostReal

/-! Promotes the independently compiled closed-UHP argument from the
interrupted UNREADY fixed-anchor drafts into this new disjoint lane.
No draft module is imported; all actual boundary and mass hypotheses
are discharged here by the frozen physical Volterra construction. -/
namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter MeasureTheory ExteriorJost
open scoped Topology

/-- A generic ordered-wave estimate; the actual fixed-anchor consumer
below supplies its mass bound, rather than assuming a physical error. -/
theorem axis_ordered_two_row_error {W : ℝ → ℂ} {z : ℂ} {E : ℝ}
    (hd : 0 ≤ z.re) (hz : z ≠ 0) (hi : Integrable W) (hc : Continuous W)
    (hE : mass W/‖z‖ ≤ E) (x : ℝ) :
    ‖envelope W z x-1‖ ≤ Real.exp E*E ∧
    ‖envelope W z x+flux W z x/z-1‖ ≤ 2*Real.exp E*E := by
  have hM : 0 ≤ mass W/‖z‖ := div_nonneg (mass_nonneg W) (norm_nonneg z)
  have hE0 : 0 ≤ E := hM.trans hE
  have hp := partial_le hi x
  have he : ‖envelope W z x-1‖ ≤ Real.exp E*E := by
    apply (envelope_error hd hz hi hc x).trans
    calc
      _ ≤ (Real.exp (mass W/‖z‖)/‖z‖)*mass W :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = Real.exp (mass W/‖z‖)*(mass W/‖z‖) := by ring
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr hE) hE hM (Real.exp_pos _).le
  have hf : ‖flux W z x/z‖ ≤ Real.exp E*E := by
    rw [norm_div]
    calc
      _ ≤ (Real.exp (mass W/‖z‖)*mass W)/‖z‖ :=
        div_le_div_of_nonneg_right ((flux_bound hd hz hi hc x).trans
          (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)) (norm_nonneg z)
      _ = Real.exp (mass W/‖z‖)*(mass W/‖z‖) := by ring
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr hE) hE hM (Real.exp_pos _).le
  refine ⟨he,?_⟩
  calc
    _ = ‖(envelope W z x-1)+flux W z x/z‖ := by congr 1; ring
    _ ≤ ‖envelope W z x-1‖+‖flux W z x/z‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end RWZ.RegularizedIncidenceQuadrant

namespace RWZ.RegularizedIncidenceQuadrant

theorem axis_product_unit_error {f g : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ‖f-1‖ ≤ δ) (hg : ‖g-1‖ ≤ δ) : ‖f*g-1‖ ≤ δ*(2+δ) := by
  have hgn : ‖g‖ ≤ 1+δ := by
    calc
      _ = ‖(g-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖g-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ 1+δ := by rw [norm_one]; linarith
  calc
    _ = ‖(f-1)*g+(g-1)‖ := by congr 1; ring
    _ ≤ ‖(f-1)*g‖+‖g-1‖ := norm_add_le _ _
    _ = ‖f-1‖*‖g‖+‖g-1‖ := by rw [norm_mul]
    _ ≤ δ*(1+δ)+δ := add_le_add (mul_le_mul hf hgn (norm_nonneg _) hδ) hg
    _ = _ := by ring

theorem axis_incidence_rows_error {f fp u up : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ‖f-1‖ ≤ δ) (hfp : ‖fp-1‖ ≤ δ)
    (hu : ‖u-1‖ ≤ δ) (hup : ‖up-1‖ ≤ δ) :
    ‖(f*up+fp*u)/2-1‖ ≤ δ*(2+δ) := by
  have ha := axis_product_unit_error hδ hf hup
  have hb := axis_product_unit_error hδ hfp hu
  calc
    _ = ‖((f*up-1)+(fp*u-1))/2‖ := by congr 1; ring
    _ = ‖(f*up-1)+(fp*u-1)‖/2 := by rw [norm_div]; norm_num
    _ ≤ (‖f*up-1‖+‖fp*u-1‖)/2 := div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ _ := by linarith


end RWZ.RegularizedIncidenceQuadrant

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter MeasureTheory ExteriorJost GreenKernel
open scoped Topology

/-- Exact actual closed-UHP incidence, with BOTH derivative signs fixed
by the reflected-potential UP construction. -/
theorem axis_closed_incidence_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hre : 0 ≤ s.re) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    let W : ℝ → ℂ := fun x => (physicalPotential p ell x:ℂ)
    let U : ℝ → ℂ := fun x => (physicalPotential p ell (-x):ℂ)
    PhysicalIncidence.Ainc p ell hell σ s =
      (envelope W s 0*(envelope U s 0+flux U s 0/s)+
       (envelope W s 0+flux W s 0/s)*envelope U s 0)/2 := by
  let V := physicalPotential p ell
  have hi := (physical_potential_properties p ell hell).2.1
  have hc := (physical_potential_properties p ell hell).1
  have hir : Integrable (reflectedPotential V) := reflectedPotential_integrable hi
  have hcr : Continuous (reflectedPotential V) := hc.comp continuous_neg
  have hU : HasDerivAt (fun x : ℝ => complexHorizonIN (reflectedPotential V) s (-x))
      (-complexHorizonINprime (reflectedPotential V) s 0) 0 := by
    have ht : HasDerivAt (fun x : ℝ => -x) (-1:ℝ) 0 := (hasDerivAt_id (0:ℝ)).neg
    have hf : HasDerivAt (complexHorizonIN (reflectedPotential V) s)
        (complexHorizonINprime (reflectedPotential V) s 0) (-0:ℝ) := by
      simpa only [neg_zero] using Volt.in_derivative hre hs hir hcr (0:ℝ)
    have hg : HasDerivAt (complexHorizonIN (reflectedPotential V) s ∘ (fun x : ℝ => -x))
        ((-1:ℝ) • complexHorizonINprime (reflectedPotential V) s 0) 0 :=
      hf.scomp (0:ℝ) ht
    simpa only [Function.comp_apply,neg_smul,one_smul] using hg
  dsimp only
  rw [PhysicalIncidence.Ainc,ContinuedUP.fullW_closed_eq p ell hell hσ hre hs hd]
  unfold denominator wronskianAt
  change RWZ.wronskian (complexHorizonIN V s 0)
    (deriv (complexHorizonIN V s) 0) (complexHorizonIN (reflectedPotential V) s (-0))
    (deriv (fun x : ℝ => complexHorizonIN (reflectedPotential V) s (-x)) 0)/(-2*s)=_
  rw [(Volt.in_derivative hre hs hi hc 0).deriv,hU.deriv]
  simp only [neg_zero,RWZ.wronskian,complexHorizonIN,complexHorizonINprime,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,real_envelope,real_flux]
  change (complexHorizonEnvelope V s 0 * -(s*complexHorizonEnvelope (reflectedPotential V) s 0+
      complexHorizonFlux (reflectedPotential V) s 0)-
      complexHorizonEnvelope (reflectedPotential V) s 0 *
        (s*complexHorizonEnvelope V s 0+complexHorizonFlux V s 0))/(-2*s)=_
  change _=(complexHorizonEnvelope V s 0*(complexHorizonEnvelope (reflectedPotential V) s 0+
      complexHorizonFlux (reflectedPotential V) s 0/s)+
      (complexHorizonEnvelope V s 0+complexHorizonFlux V s 0/s)*
        complexHorizonEnvelope (reflectedPotential V) s 0)/2
  field_simp
  ring

/-- Actual incidence error throughout the nonzero closed UHP, including
the Re(s)=0 endpoints. No caller continuity, unit error or W bound. -/
theorem axis_actual_closed_incidence_error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, (σ=1 ∨ σ=-1) → ∀ s : ℂ,
      0 ≤ s.re → 1 ≤ ‖s‖ → 0 ≤ (damping s σ).re →
      ‖PhysicalIncidence.Ainc p ell hell σ s-1‖ ≤ C/‖s‖ := by
  let V := physicalPotential p ell
  let Q := potentialMass V
  let C := 4*Real.exp Q*Q+4*(Real.exp Q)^2*Q^2+1
  have hQ : 0 ≤ Q := integral_nonneg fun x => abs_nonneg _
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro σ hσ s hre hR hd
  have hn : 0 < ‖s‖ := by linarith
  have hs : s ≠ 0 := norm_pos_iff.mp hn
  let W : ℝ → ℂ := fun x => (V x:ℂ)
  let U : ℝ → ℂ := fun x => (V (-x):ℂ)
  have hi := (physical_potential_properties p ell hell).2.1
  have hc := (physical_potential_properties p ell hell).1
  have hW : Integrable W := Complex.ofRealCLM.integrable_comp hi
  have hU : Integrable U := Complex.ofRealCLM.integrable_comp hi.comp_neg
  have hWc : Continuous W := Complex.continuous_ofReal.comp hc
  have hUc : Continuous U := Complex.continuous_ofReal.comp (hc.comp continuous_neg)
  have hMW : mass W=Q := by simp only [mass,W,Q,potentialMass,Complex.norm_real,Real.norm_eq_abs]
  have hMU : mass U=Q := by
    change (∫ x : ℝ, ‖(V (-x):ℂ)‖)=Q
    simpa only [Complex.norm_real,Real.norm_eq_abs,Q,potentialMass] using
      (integral_neg_eq_self (fun x => |V x|) volume)
  have heW := axis_ordered_two_row_error hre hs hW hWc (le_of_eq (congrArg (·/‖s‖) hMW)) 0
  have heU := axis_ordered_two_row_error hre hs hU hUc (le_of_eq (congrArg (·/‖s‖) hMU)) 0
  have hr : Q/‖s‖ ≤ Q := (div_le_iff₀ hn).mpr (le_mul_of_one_le_right hQ hR)
  let δ := 2*Real.exp Q*Q/‖s‖
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have he : Real.exp (Q/‖s‖)*(Q/‖s‖) ≤ Real.exp Q*Q/‖s‖ := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hr) (div_nonneg hQ hn.le)
  have he1 : Real.exp (Q/‖s‖)*(Q/‖s‖) ≤ δ := by
    apply he.trans
    calc
      _ ≤ 2*(Real.exp Q*Q/‖s‖) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = δ := by dsimp [δ]; ring
  have he2 : 2*Real.exp (Q/‖s‖)*(Q/‖s‖) ≤ δ := by
    calc
      _ = 2*(Real.exp (Q/‖s‖)*(Q/‖s‖)) := by ring
      _ ≤ 2*(Real.exp Q*Q/‖s‖) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = δ := by dsimp [δ]; ring
  rw [axis_closed_incidence_formula p ell hell hσ hre hs hd]
  apply (axis_incidence_rows_error hδ (heW.1.trans he1) (heW.2.trans he2)
    (heU.1.trans he1) (heU.2.trans he2)).trans
  have hsq : 1 ≤ ‖s‖^2 := by nlinarith
  have hterm : 0 ≤ 4*(Real.exp Q)^2*Q^2 := by positivity
  have hdiv : (4*(Real.exp Q)^2*Q^2)/‖s‖^2 ≤ (4*(Real.exp Q)^2*Q^2)/‖s‖ :=
    div_le_div_of_nonneg_left hterm hn (by nlinarith)
  have hid : δ*(2+δ)=(4*Real.exp Q*Q)/‖s‖+(4*(Real.exp Q)^2*Q^2)/‖s‖^2 := by
    dsimp [δ]
    ring
  rw [hid]
  dsimp [C]
  have hpos : 0 < 1/‖s‖ := by positivity
  rw [add_div,add_div]
  linarith

end RWZ.RegularizedIncidenceQuadrant
