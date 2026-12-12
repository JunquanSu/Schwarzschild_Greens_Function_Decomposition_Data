import RWZ.ExteriorMatchingEndpointModes
import RWZ.ExteriorMatchingEndpointGeometry

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

theorem averaged_unit_errors {x y : ℂ} {ε : ℝ}
    (hx : ‖x-1‖ ≤ ε) (hy : ‖y-1‖ ≤ ε) :
    ‖(x+y)/2-1‖ ≤ ε ∧ ‖(x-y)/2‖ ≤ ε := by
  have hplus := (norm_add_le (x-1) (y-1)).trans (add_le_add hx hy)
  have hminus := (norm_sub_le (x-1) (y-1)).trans (add_le_add hx hy)
  constructor
  · rw [show (x+y)/2-1 = ((x-1)+(y-1))/2 by ring,norm_div]
    norm_num only [norm_ofNat]
    linarith
  · rw [show x-y = (x-1)-(y-1) by ring,norm_div]
    norm_num only [norm_ofNat]
    linarith

/-- An exact variation integral bound with fixed free real growth.
The actual q bound is later supplied by Subinterval, not assumed as a
matching conclusion; the potential mass is supplied by MAIN's tail. -/
theorem scaled_mode_source_bound {k E : ℂ} {w q : ℝ → ℂ} {a B T M D : ℝ}
    (hE0 : E ≠ 0) (hw : Continuous w) (hq : Continuous q)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hD : 0 ≤ D) (hk : |k.re| ≤ a)
    (hT : 0 ≤ T) (hTB : T ≤ B) (hqM : ∀ u ∈ Icc 0 T, ‖q u‖ ≤ M) (hE : ‖E⁻¹‖ ≤ D) :
    ‖∫ u in (0:ℝ)..T, Complex.exp (k*(u:ℂ))*w u*q u/(2*E)‖ ≤
      (Real.exp (a*B)*M*D/2)*(∫ u in (0:ℝ)..T, ‖w u‖) := by
  let f : ℝ → ℂ := fun u => Complex.exp (k*(u:ℂ))*w u*q u/(2*E)
  have hc : Continuous f := (((by fun_prop : Continuous (fun u : ℝ => Complex.exp (k*(u:ℂ)))).mul hw).mul hq).div_const _
  have hm : Continuous (fun u : ℝ => (Real.exp (a*B)*M*D/2)*‖w u‖) := continuous_const.mul hw.norm
  have hb (u : ℝ) (hu : u ∈ Icc 0 T) : ‖f u‖ ≤ (Real.exp (a*B)*M*D/2)*‖w u‖ := by
    have he := free_phase_bound ha hk hu.1 (hu.2.trans hTB)
    have heq : ‖f u‖ = ((‖Complex.exp (k*(u:ℂ))‖*‖q u‖)*(‖E⁻¹‖/2))*‖w u‖ := by
      dsimp [f]
      simp only [norm_div,norm_mul,norm_inv,norm_ofNat]
      ring
    rw [heq]
    have hprod := mul_le_mul he (hqM u hu) (norm_nonneg _) (Real.exp_pos _).le
    have hi := div_le_div_of_nonneg_right hE (by norm_num : (0:ℝ) ≤ 2)
    have hh := mul_le_mul hprod hi (by positivity : 0 ≤ ‖E⁻¹‖/2)
      (mul_nonneg (Real.exp_pos _).le hM)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (by ring)
  calc
    _ ≤ ∫ u in (0:ℝ)..T, ‖f u‖ := intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ u in (0:ℝ)..T, (Real.exp (a*B)*M*D/2)*‖w u‖ :=
      intervalIntegral.integral_mono_on hT (hc.norm.intervalIntegrable 0 T) (hm.intervalIntegrable 0 T) hb
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem reciprocal_mode_reconstruction (k E : ℂ) (q p : ℝ → ℂ) (T : ℝ) (hE : E ≠ 0) :
    q T/(E*Complex.exp (k*(T:ℂ)))-1 =
      (plusMode k q p T/(2*E)-1)+Complex.exp (-2*k*(T:ℂ))*minusMode k q p T/(2*E) ∧
    p T/(E*Complex.exp (k*(T:ℂ)))-1 =
      (plusMode k q p T/(2*E)-1)-Complex.exp (-2*k*(T:ℂ))*minusMode k q p T/(2*E) := by
  have he : Complex.exp (-2*k*(T:ℂ)) =
      (Complex.exp (k*(T:ℂ)))⁻¹*(Complex.exp (k*(T:ℂ)))⁻¹ := by
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1
    ring
  rw [he]
  simp only [plusMode,minusMode,show -k*(T:ℂ) = -(k*(T:ℂ)) by ring,Complex.exp_neg]
  constructor <;> field_simp [hE,Complex.exp_ne_zero] <;> ring

end RWZ.ExteriorMatchingEndpoint
