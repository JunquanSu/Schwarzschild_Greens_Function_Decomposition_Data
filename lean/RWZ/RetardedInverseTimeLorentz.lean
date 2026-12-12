import RWZ.RetardedInverseTimeRectangle
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace RWZ.RetardedInverseTime
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

/-- Exact whole-line Lorentzian integral; no finite frequency cutoff. -/
theorem lorentz_integral {b:ℝ} (hb:0<b) :
    (∫ ξ:ℝ, (b^2+ξ^2)⁻¹)=Real.pi/b := by
  have hi := MeasureTheory.Measure.integral_comp_div (fun x:ℝ => (1+x^2)⁻¹) b
  rw [integral_univ_inv_one_add_sq,abs_of_pos hb,smul_eq_mul] at hi
  have he : (fun ξ:ℝ => (b^2+ξ^2)⁻¹) =
      (fun ξ:ℝ => (b^2)⁻¹*(1+(ξ/b)^2)⁻¹) := by
    funext ξ
    field_simp [hb.ne']
    <;> ring
  rw [he,integral_const_mul,hi]
  field_simp [hb.ne']
  ring

theorem lorentz_integrable {b:ℝ} (hb:0<b) :
    Integrable (fun ξ:ℝ => (b^2+ξ^2)⁻¹) := by
  have hi := (MeasureTheory.integrable_comp_div_iff (fun x:ℝ => (1+x^2)⁻¹) hb.ne').mpr
    integrable_inv_one_add_sq
  have he : (fun ξ:ℝ => (b^2+ξ^2)⁻¹) =
      (fun ξ:ℝ => (b^2)⁻¹*(1+(ξ/b)^2)⁻¹) := by
    funext ξ
    field_simp [hb.ne']
    <;> ring
  rw [he]
  exact hi.const_mul _

end RWZ.RetardedInverseTime
