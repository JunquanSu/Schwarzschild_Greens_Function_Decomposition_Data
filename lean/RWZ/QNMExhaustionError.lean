import RWZ.QNMExhaustionModel
import RWZ.QuadrantMaximumActual

namespace RWZ.QNMExhaustion
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- Actual uniform quadrant matching, at actual ordinary zeros. The
small model is derived, never supplied as a physical hypothesis. -/
theorem actual_RW_zero_model_small (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ, 1≤R0 ∧ ∀ s : ℂ, s.re≤0 → s.im<0 → R0≤‖s‖ →
      PhysicalIncidence.Ainc .axial ell hell 1 s=0 → ‖PhysicalQNM.model s‖≤1/64 := by
  obtain ⟨a,C,ha,hC,hb⟩ := actual_RW_quadrant_rate ell hell
  let t := max a (64*C+1)
  have hat : a≤t := le_max_left _ _
  have hCt : 64*C+1≤t := le_max_right _ _
  have ht : 1≤t := ha.trans hat
  have ht3 : t≤t^3 := by nlinarith only [ht,sq_nonneg (t-1)]
  refine ⟨t^3,ht.trans ht3,?_⟩
  intro s hre him hn hz
  let k : ℂ := Complex.I*s
  have hkn : ‖k‖=‖s‖ := by simp [k,norm_mul]
  have hkRe : 0<k.re := by simpa [k,Complex.mul_re] using neg_pos.mpr him
  have hkIm : k.im≤0 := by simpa [k,Complex.mul_im] using hre
  have hroot := nonnegative_le_real_cube_root (zero_le_one.trans ht) (norm_nonneg k) (by rwa [hkn])
  have hrootpos : 0<‖k‖^(1/3:ℝ) := by linarith
  have hh := hb k hkRe.le hkIm (by rw [hkn];exact hat.trans (ht3.trans hn))
  have hsmall : ‖RegularizedIncidenceQuadrant.error .axial ell hell k‖≤1/64 :=
    hh.trans ((div_le_iff₀ hrootpos).mpr (by linarith))
  have hs : -Complex.I*k=s := by simp [k,←mul_assoc]
  rw [RegularizedIncidenceQuadrant.error,
    RegularizedIncidenceQuadrant.value_eq_actual .axial ell hell hkRe,hs,hz,
    mul_zero,zero_sub,norm_neg] at hsmall
  have hmodel : incidenceModel k=PhysicalQNM.model s := by
    unfold incidenceModel PhysicalQNM.model k
    congr 2
    ring
  rwa [hmodel] at hsmall

end RWZ.QNMExhaustion
