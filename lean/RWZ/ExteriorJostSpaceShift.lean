import RWZ.ExteriorJostSpaceSeries

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem kernel_shift (z : ℂ) (x u a : ℝ) :
    complexHorizonKernel z x u = complexHorizonKernel z (x-a) (u-a) := by
  unfold complexHorizonKernel
  rw [show x-a-(u-a) = x-u by ring]

/-- Translation of actual ordered iterates follows by a measure-preserving
change of integration variable, not a frequency or sheet symmetry. -/
theorem term_shift (W : ℝ → ℂ) (z : ℂ) (a : ℝ) (n : ℕ) (x : ℝ) :
    term (fun u => W (u-a)) z n x = term W z n (x-a) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [term]
    calc
      _ = ∫ u : ℝ, complexHorizonKernel z (x-a) (u-a)*W (u-a)*term W z n (u-a) := by
        apply integral_congr_ae
        filter_upwards [] with u
        rw [ih u,kernel_shift z x u a]
      _ = _ := by
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self
          (fun u => complexHorizonKernel z (x-a) u*W u*term W z n u) (-a)

theorem envelope_shift (W : ℝ → ℂ) (z : ℂ) (a x : ℝ) :
    envelope (fun u => W (u-a)) z x = envelope W z (x-a) := by
  unfold envelope
  exact tsum_congr (fun n => term_shift W z a n x)

theorem base_potential_shift (p : Parity) (ell : ℕ) (X : ℂ) (σ t u : ℝ) :
    basePotential p ell (X+speed σ*(t:ℂ)) σ u = basePotential p ell X σ (u-t) := by
  have he : linePoint (X+speed σ*(t:ℂ)) σ u = linePoint X σ (u-t) := by
    unfold linePoint
    push_cast
    ring
  simp only [basePotential,he]

theorem spatial_envelope_shift (p : Parity) (ell : ℕ) (X z : ℂ) (σ t x : ℝ) :
    envelope (basePotential p ell (X+speed σ*(t:ℂ)) σ) z x =
      envelope (basePotential p ell X σ) z (x-t) := by
  rw [show basePotential p ell (X+speed σ*(t:ℂ)) σ =
    (fun u => basePotential p ell X σ (u-t)) from funext (fun u => base_potential_shift p ell X σ t u)]
  exact envelope_shift _ _ _ _

theorem base_potential_real (p : Parity) (ell : ℕ) (h σ : ℝ) :
    basePotential p ell (h:ℂ) σ = rayPotential p ell h σ := by
  funext u
  have he : linePoint (h:ℂ) σ u = exteriorRayPoint h 0 σ (-u) := by
    unfold linePoint exteriorRayPoint speed
    push_cast
    ring
  simp only [basePotential,rayPotential,he]

theorem spatial_jost_line (p : Parity) (ell : ℕ) (X s : ℂ) (σ t : ℝ) :
    spatialJost p ell σ s (X+speed σ*(t:ℂ)) =
      Complex.exp (-s*X)*wave (basePotential p ell X σ) (damping s σ) (-t) := by
  rw [spatialJost,spatial_envelope_shift]
  simp only [zero_sub]
  unfold wave
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  simp only [damping,Complex.ofReal_neg]
  ring

/-- The holomorphic spatial function restricts to the previously
constructed ACTUAL vertical-ray Jost value, with its exact phase. -/
theorem spatial_jost_ray (p : Parity) (ell : ℕ) (h σ t : ℝ) (s : ℂ) :
    spatialJost p ell σ s (exteriorRayPoint h 0 σ t) = outgoingJost p ell h σ s t := by
  have he : exteriorRayPoint h 0 σ t = (h:ℂ)+speed σ*(t:ℂ) := by
    unfold exteriorRayPoint speed
    push_cast
    ring
  rw [he,spatial_jost_line,base_potential_real]
  rfl

end RWZ.ExteriorJost
