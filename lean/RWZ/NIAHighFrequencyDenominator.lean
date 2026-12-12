import RWZ.NIAHighFrequencyNormalization
import RWZ.PhysicalIncidenceN1

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

theorem norm_lower_from_model {A B : ℂ} (hB : 1≤‖B‖) (he : ‖A-B‖≤1/2) :
    1/2≤‖A‖ ∧ A≠0 := by
  have ht := norm_add_le (B-A) A
  rw [sub_add_cancel,norm_sub_rev] at ht
  have hn : 1/2≤‖A‖ := by linarith
  exact ⟨hn,norm_pos_iff.mp (by linarith)⟩

/-- Actual real-axis incidence floor, including every high lattice point.
All physical error premises are discharged by frozen actual N1. The floor
is on the REAL axis; no pole-free whole complex disk is asserted. -/
theorem actual_rw_denominator (ell : ℕ) (hell : 2≤ell) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν →
      ‖normalizedA .axial ell hell 1 ν (-(ν:ℂ))-modelWaveDenominator (2*Real.pi*ν)‖≤C/Real.sqrt ν ∧
      1/2≤‖normalizedA .axial ell hell 1 ν (-(ν:ℂ))‖ ∧
      PhysicalIncidenceProjector.hatA .axial ell hell 1 ν 1 (-(ν:ℂ))≠0 := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := PhysicalIncidenceN1.actual_plus_error ell hell (a:=1) (by norm_num)
  let ν0 := max R0 (max 1 (C^2))
  refine ⟨ν0,C,lt_of_lt_of_le hR0 (le_max_left _ _),hC,?_⟩
  intro ν hν
  have hνR : R0≤ν := (le_max_left _ _).trans hν
  have hν1 : 1≤ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hνC : C^2≤ν := (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hνp : 0<ν := zero_lt_one.trans_le hν1
  have hsqrt : 0<Real.sqrt ν := Real.sqrt_pos.mpr hνp
  have hCsqrt : C≤Real.sqrt ν := by nlinarith [Real.sq_sqrt hνp.le]
  have hratio : C/Real.sqrt ν≤1 := (div_le_one hsqrt).mpr hCsqrt
  have he0 := hb ν hνR (-(ν:ℂ)) (by simp : ‖-(ν:ℂ)+(ν:ℂ)‖≤(1:ℝ))
  have he : ‖normalizedA .axial ell hell 1 ν (-(ν:ℂ))-
      modelWaveDenominator (2*Real.pi*ν)‖≤(1/2)*(C/Real.sqrt ν) := by
    rw [←normalizing_phase_incidence_model,normalizedA,←mul_sub,norm_mul,normalizing_phase_norm]
    exact mul_le_mul_of_nonneg_left he0 (by norm_num)
  have hhalf : ‖normalizedA .axial ell hell 1 ν (-(ν:ℂ))-
      modelWaveDenominator (2*Real.pi*ν)‖≤1/2 :=
    he.trans (by nlinarith only [hratio])
  have hn := norm_lower_from_model (model_wave_denominator_lower _) hhalf
  refine ⟨he.trans (by nlinarith [div_nonneg hC.le hsqrt.le]),hn.1,?_⟩
  intro hz
  apply hn.2
  simp only [normalizedA,hz,mul_zero]

end RWZ.NIAHighFrequency
