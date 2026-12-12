import RWZ.Tortoise

namespace RWZ
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology

/-- L1-integrability of the actual axial potential on the whole tortoise line.
The proof uses its explicit bounded primitive, not an assumed L1 bound. -/
theorem physical_rw_integrable {L : ℝ} (hL : 6 ≤ L) : Integrable (physicalRW L) := by
  let P : ℝ → ℝ := fun X => -L*exteriorZ X+(3/2:ℝ)*(exteriorZ X)^2
  have hF (X : ℝ) : -L ≤ P X ∧ P X ≤ 0 := by
    rcases exterior_z_mem X with ⟨hz0,hz1⟩
    have hs : (exteriorZ X)^2 ≤ exteriorZ X := by nlinarith
    have hLz : 6*exteriorZ X ≤ L*exteriorZ X := mul_le_mul_of_nonneg_right hL hz0.le
    have hLz' : L*exteriorZ X ≤ L := mul_le_of_le_one_right (by linarith) hz1.le
    dsimp [P]
    constructor <;> nlinarith [sq_nonneg (exteriorZ X)]
  have hnorm : (fun X => ‖physicalRW L X‖) = physicalRW L := by
    funext X
    exact Real.norm_of_nonneg (physical_rw_positive hL X).le
  apply integrable_of_intervalIntegral_norm_bounded (a := fun R : ℝ => -R) (b := fun R => R)
    (l := atTop) L
  · intro R
    exact ((physical_rw_continuous L).intervalIntegrable (-R) R).1
  · exact tendsto_neg_atTop_atBot
  · exact tendsto_id
  · apply Eventually.of_forall
    intro R
    rw [hnorm]
    have he : (∫ X in (-R)..R, physicalRW L X) = P R-P (-R) :=
      integral_eq_sub_of_hasDerivAt (fun X _ => physical_rw_primitive L X)
        ((physical_rw_continuous L).intervalIntegrable (-R) R)
    rw [he]
    linarith [(hF R).2,(hF (-R)).1]

/-- Actual RW rational potential in tortoise coordinates: strict upper arc
closure for its constructed Born Green kernel, with no physical estimate premise. -/
theorem physical_rw_upper_arc {L : ℝ} (hL : 6 ≤ L) (T x y : ℝ) (hT : T < |x-y|) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, ‖upperBornDensity (physicalRW L) R T x y θ‖)
      atTop (𝓝 0) :=
  upper_born_absolute_arc_vanishes (physical_rw_continuous L).measurable
    (physical_rw_integrable hL) T x y hT
end RWZ
