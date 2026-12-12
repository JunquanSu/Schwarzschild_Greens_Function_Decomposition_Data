import RWZ.HorizonFloquetAnchor
import RWZ.HorizonObstructionLeaverLambert

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

noncomputable def radius : ℝ := 1/(4*Real.exp 2)
noncomputable def argument (q : ℂ) : ℂ := HorizonObstructionLeaver.horizonCoordinate q

theorem radius_positive : 0<radius := by unfold radius;positivity

theorem radius_le_quarter : radius≤1/4 := by
  have he : 1≤Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  unfold radius
  apply (div_le_iff₀ (by positivity : 0<4*Real.exp 2)).mpr
  nlinarith

theorem small_norm {q : ℂ} (hq : ‖q‖<radius) : ‖q‖<1 := by
  linarith [radius_le_quarter]

theorem argument_bound {q : ℂ} (hq : ‖q‖<radius) : ‖argument q‖<1 := by
  have hq1 := small_norm hq
  have hr : (1+q).re≤2 := by
    simp only [Complex.add_re,Complex.one_re]
    linarith [Complex.re_le_norm q]
  calc
    ‖argument q‖=‖q‖*Real.exp (1+q).re := by rw [argument,HorizonObstructionLeaver.horizonCoordinate,norm_mul,norm_neg,Complex.norm_exp]
    _≤‖q‖*Real.exp 2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (norm_nonneg _)
    _<radius*Real.exp 2 := mul_lt_mul_of_pos_right hq (Real.exp_pos _)
    _=1/4 := by unfold radius;field_simp;ring
    _<1 := by norm_num

/-- The actual contraction inverse equals the proposed radial coordinate;
the inverse equation is proved, not supplied by the caller. -/
theorem actual_lambert_radial_inverse {q : ℂ} (hq : ‖q‖<radius) :
    physicalComplexRho (argument q)=1+q := by
  exact HorizonObstructionLeaver.actual_Lambert_coordinate (small_norm hq).le (argument_bound hq)

theorem actual_RW_radial_source (L : ℝ) {q : ℂ} (hq : ‖q‖<radius) :
    physicalComplexRW L (argument q)=complexRWPotential L (1+q) := by
  rw [physicalComplexRW,actual_lambert_radial_inverse hq]

theorem positive_lattice_nonresonant {N : ℕ} (hN : 0<N) : HorizonNonresonant ((N:ℂ)/2) := by
  intro m hm hz
  have hr := congrArg Complex.re hz
  norm_num at hr
  have hN' : (0:ℝ)<(N:ℝ) := Nat.cast_pos.mpr hN
  have hm' : (0:ℝ)<(m:ℝ) := Nat.cast_pos.mpr hm
  linarith

end RWZ.HorizonRadialCompanion
