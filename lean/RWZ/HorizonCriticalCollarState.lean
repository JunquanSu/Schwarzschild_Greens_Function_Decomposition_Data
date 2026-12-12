import RWZ.HorizonCriticalCollarPotential

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The ACTUAL convergent physical Frobenius continuation, normalized by
-s in its second row. It is tied to the real canonical anchor below. -/
noncomputable def horizonCriticalState (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (R t : ℝ) : RadialState :=
  (physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w s (horizonCriticalCollarPoint R t),
    physicalFrobeniusHorizonState (horizonArcExpansion p ell hell).w s (horizonCriticalCollarPoint R t)/(-s))

theorem horizon_critical_collar_state_floquet (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (R t : ℝ) :
    horizonCriticalState p ell hell s R t=horizonFloquetState p ell hell (-s) s (1/R) (Real.pi+t/R) := by
  unfold horizonCriticalState horizonFloquetState
  rw [horizon_critical_collar_floquet_path]

theorem horizon_critical_collar_state_anchor (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : HorizonNonresonant s) {R : ℝ} (hR : 0<R) :
    horizonCriticalState p ell hell s R (-Real.pi*R)=
      horizonFloquetCanonicalState p ell hell (-s) s (-1/R) := by
  rw [horizon_critical_collar_state_floquet]
  have ht : Real.pi+(-Real.pi*R)/R=0 := by field_simp
  rw [ht,horizon_floquet_actual_anchor p ell hell (-s) s hs (1/R) (one_div_pos.mpr hR)]
  congr 1
  ring

/-- BOTH physical scaled-state rows along the actual left collar, with
EXACT affine Jacobian -i*s/R. Potential identification uses the actual
horizon Taylor source, not a right-exterior substitution. -/
theorem horizon_critical_collar_state_rows (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) {R : ℝ} (hR : 0<R) (t : ℝ) :
    HasDerivAt (fun u => (horizonCriticalState .axial ell hell s R u).1)
      (besselAffineFrameDiskTangent s R*(horizonCriticalState .axial ell hell s R t).2) t ∧
    HasDerivAt (fun u => (horizonCriticalState .axial ell hell s R u).2)
      (besselAffineFrameDiskTangent s R*
        ((1+3/(4*(horizonCriticalScaled s R t)^2))+horizonCriticalCoefficient ell s R t)*
          (horizonCriticalState .axial ell hell s R t).1) t := by
  have hX := horizon_critical_collar_point_left hR t
  have hd := horizon_floquet_physical_system .axial ell hell s (horizonCriticalCollarPoint R t) hs hX
  constructor
  · convert hd.1.scomp t (horizon_critical_collar_path_derivative R t) using 1
    simp only [horizonCriticalState,Function.comp_apply,smul_eq_mul,besselAffineFrameDiskTangent]
    field_simp [hs0,Complex.ofReal_ne_zero.mpr hR.ne']
    ring
  · convert (hd.2.scomp t (horizon_critical_collar_path_derivative R t)).div_const (-s) using 1
    simp only [horizonCriticalState,Function.comp_apply,smul_eq_mul,besselAffineFrameDiskTangent,
      horizonCriticalCoefficient,horizonCriticalPotential,horizonArcPotentialSeries]
    field_simp [hs0,Complex.ofReal_ne_zero.mpr hR.ne']
    ring

/-- Exact positive spatial winding of the SAME actual continuation. A
periodic potential argument does NOT reset the canonical wave phase. -/
theorem horizon_critical_collar_state_phase (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    horizonCriticalState p ell hell s R (t+2*Real.pi*R)=
      horizonFloquetMultiplier s • horizonCriticalState p ell hell s R t := by
  rw [horizon_critical_collar_state_floquet,horizon_critical_collar_state_floquet]
  have ht : Real.pi+(t+2*Real.pi*R)/R=(Real.pi+t/R)+2*Real.pi := by field_simp; ring
  rw [ht,horizon_floquet_state_phase]

/-- The actual collar is the below-to-above segment around angle pi of
the physical positive horizon winding; it stays inside a single period. -/
theorem horizon_critical_collar_period_window {R : ℝ} (hR : 1≤R) {t : ℝ} (ht : |t|≤sqrt R) :
    0<Real.pi+t/R ∧ Real.pi+t/R<2*Real.pi := by
  have hp : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hsq := sq_sqrt hp.le
  have hsR : sqrt R≤R := by nlinarith [sqrt_nonneg R]
  have ha : |t/R|≤1 := by rw [abs_div,abs_of_pos hp]; exact (div_le_one hp).mpr (ht.trans hsR)
  have hh := abs_le.mp ha
  have hpi : (1:ℝ)<Real.pi := by linarith [Real.two_le_pi]
  constructor <;> linarith

end RWZ
