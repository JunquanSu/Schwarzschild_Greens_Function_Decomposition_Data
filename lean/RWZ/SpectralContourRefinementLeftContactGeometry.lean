import RWZ.SpectralContourRefinementOriginBound
import RWZ.LowFrequencyAmplitudeBankArc
import RWZ.ReflectedLowerContoursIdentity
import RWZ.HorizonOriginDirect

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory ASFrequencyIndentation
open scoped Topology

noncomputable def bank (left : Bool) : ℝ := if left then -1 else 1
noncomputable def lo (left : Bool) : ℝ := if left then Real.pi/2 else 0
noncomputable def hi (left : Bool) : ℝ := if left then Real.pi else Real.pi/2

/-- Each actual half-circle is joined from two ordinary quarter integrals.
The upper parameter runs pi down to0; lower uses its explicit reversed-angle
version pi down to0, identified with -pi up to0 in the later dictionary. -/
noncomputable def kPoint (upper : Bool) (r θ : ℝ) : ℂ :=
  ASFrequencyIndentation.point 0 (HorizonOriginDirect.side upper) r θ

noncomputable def kTangent (upper : Bool) (r θ : ℝ) : ℂ :=
  tangent (HorizonOriginDirect.side upper) r θ

theorem bank_sign (left : Bool) : bank left=1 ∨ bank left= -1 := by
  cases left <;> simp [bank]

theorem quarter_order (left : Bool) : 0≤lo left ∧ lo left≤hi left ∧ hi left≤Real.pi := by
  have hp := Real.pi_pos
  cases left with
  | false =>
    change 0≤(0:ℝ) ∧ 0≤Real.pi/2 ∧ Real.pi/2≤Real.pi
    exact ⟨le_rfl,by linarith,by linarith⟩
  | true =>
    change 0≤Real.pi/2 ∧ Real.pi/2≤Real.pi ∧ Real.pi≤Real.pi
    exact ⟨by linarith,by linarith,le_rfl⟩

theorem kPoint_norm (upper : Bool) (r θ : ℝ) : ‖kPoint upper r θ‖=|r| := by
  simp [kPoint,ASFrequencyIndentation.point,radial_norm]

theorem kPoint_ne_zero (upper : Bool) {r : ℝ} (hr : r≠0) (θ : ℝ) :
    kPoint upper r θ≠0 := by
  simpa only [kPoint,ASFrequencyIndentation.point,zero_add] using
    radial_ne_zero (HorizonOriginDirect.side upper) θ hr

theorem kTangent_norm (upper : Bool) {r : ℝ} (hr : 0<r) (θ : ℝ) :
    ‖kTangent upper r θ‖=r := by
  have hσ : HorizonOriginDirect.side upper=1 ∨ HorizonOriginDirect.side upper= -1 := by
    cases upper <;> simp [HorizonOriginDirect.side]
  simp only [kTangent,tangent,norm_mul,tangent_multiplier_norm hσ,one_mul,radial_norm,abs_of_pos hr]

theorem kPoint_closed_bank (upper left : Bool) {r θ : ℝ} (hr : 0<r)
    (hθ : θ∈Icc (lo left) (hi left)) : 0≤bank left*(kPoint upper r θ).re := by
  have hre : (kPoint upper r θ).re=r*Real.cos θ := by
    cases upper <;> simp [kPoint,ASFrequencyIndentation.point,radial,HorizonOriginDirect.side,
      Complex.mul_re,Complex.mul_im,Complex.exp_re]
  rw [hre]
  cases left with
  | false =>
    have hc : 0≤Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by simpa [lo] using (show -(Real.pi/2)≤θ by have := hθ.1;simp [lo] at this;linarith [Real.pi_pos]),by simpa [hi] using hθ.2⟩
    simpa [bank] using mul_nonneg hr.le hc
  | true =>
    have hc : Real.cos θ≤0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by simpa [lo] using hθ.1) (by have := hθ.2;simp [hi] at this;linarith [Real.pi_pos])
    simp only [bank,↓reduceIte,neg_one_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hc)

end RWZ.SpectralContourRefinement.LeftContact
