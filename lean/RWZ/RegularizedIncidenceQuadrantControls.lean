import RWZ.RegularizedIncidenceQuadrant
import RWZ.ExteriorJostControls

namespace RWZ.RegularizedIncidenceQuadrant.Controls
open Complex ExteriorJost PhysicalIncidenceProjector

theorem frequency_roundtrip (k : ℂ) : I*(-I*k)=k := by ring_nf; simp [I_sq]

/-- Exact zero-potential ordered columns, not freely assigned states. -/
theorem free_actual_incidence {s : ℂ} (hs : s ≠ 0) :
    RWZ.wronskian (wave (fun _ => 0) s 0) (wavePrime (fun _ => 0) s 0)
      (wave (fun _ => 0) s 0) (-wavePrime (fun _ => 0) s 0)/(-2*s)=1 := by
  simp only [zero_wave,zero_wave_prime,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,RWZ.wronskian]
  field_simp [hs]
  ring

theorem free_missing_two {s : ℂ} (hs : s ≠ 0) : RWZ.wronskian 1 s 1 (-s)/(-s)=2 := by
  unfold RWZ.wronskian
  field_simp [hs]
  ring

theorem free_wrong_source_sign {s : ℂ} (hs : s ≠ 0) : RWZ.wronskian 1 s 1 (-s)/(2*s)= -1 := by
  unfold RWZ.wronskian
  field_simp [hs]
  ring

theorem genuine_bank : (damping (-2-I) 1).re=1 := by norm_num [damping,speed]
theorem wrong_bank : (damping (-2-I) (-1)).re= -1 := by norm_num [damping,speed]

theorem lattice_factor (N : ℕ) : factor (-((N:ℂ)/2))=0 :=
  PhysicalIncidenceProjector.Controls.factor_lattice N

/-- A model control distinguishing the analytic limit from a raw
assigned zero product. This does not assume an actual N1 center value. -/
theorem model_lattice_value : incidenceModel (-I)=4 := by
  have he : Complex.exp (-(4*Real.pi:ℂ)*(-I))=1 := by
    convert Complex.exp_nat_mul_two_pi_mul_I 2 using 1
    congr 1
    push_cast
    ring
  simp only [incidenceModel,he]
  norm_num

theorem model_raw_lattice_not_extension : factor (-1)*incidenceModel (-I) ≠ incidenceModel (-I) := by
  have hf := lattice_factor 2
  norm_num at hf
  rw [hf,zero_mul,model_lattice_value]
  norm_num

theorem wrong_bank_model : (1+3*(1/2:ℂ)^2) ≠ 1+3*(1/2:ℂ)⁻¹^2 := by norm_num

theorem bounded_columns_can_have_zero_W : RWZ.wronskian 1 1 1 1=0 := by norm_num [RWZ.wronskian]

theorem wrong_nonresonance_rejected : ¬ HorizonNonresonant (-(1:ℂ)/2) := by
  intro hn
  exact hn 1 (by decide) (by ring)

theorem strict_actual_dictionary : value .axial 2 (by decide) (1-I)=
    (1-Complex.exp (-(4*Real.pi:ℂ)*(1-I)))*
      PhysicalIncidence.Ainc .axial 2 (by decide) 1 (-I*(1-I)) :=
  value_eq_actual .axial 2 (by decide) (by norm_num)

end RWZ.RegularizedIncidenceQuadrant.Controls
