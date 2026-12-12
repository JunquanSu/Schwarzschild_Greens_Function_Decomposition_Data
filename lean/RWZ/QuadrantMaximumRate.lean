import RWZ.QuadrantMaximumCompare

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem nonnegative_le_real_cube_root {c R : ℝ} (_hc : 0≤c) (hR : 0≤R)
    (h : c^3≤R) : c≤R^(1/3:ℝ) := by
  have ht : 0≤R^(1/3:ℝ) := Real.rpow_nonneg hR _
  have ht3 : (R^(1/3:ℝ))^3=R := by
    rw [←Real.rpow_mul_natCast hR]
    norm_num
  by_contra hh
  have hlt : R^(1/3:ℝ)<c := lt_of_not_ge hh
  have hc0 : 0<c := ht.trans_lt hlt
  have hsq : (R^(1/3:ℝ))^2+R^(1/3:ℝ)*c+c^2>0 := by positivity
  have hp := mul_pos (sub_pos.mpr hlt) hsq
  nlinarith only [hp,ht3,h]

/-- The optimal radius is parametrized by t, with |k|=t^3 and r=t^2.
This avoids imposing any choice of branches on the complex frequency. -/
theorem quadrant_axis_decay_cubic {f : ℂ → ℂ} {a C M t : ℝ} {k : ℂ}
    (ht : 1<t) (ha : a≤t^2) (hC : 0≤C) (hM : 0≤M)
    (hf : ∀ R : ℝ, DiffContOnCl ℂ f (fourthQuadrantAnnulus (t^2) R))
    (hbound : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ → ‖f z‖≤M)
    (haxis : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ →
      (z.re=0 ∨ z.im=0) → ‖f z‖≤C/Real.sqrt ‖z‖)
    (hkre : 0≤k.re) (hkim : k.im≤0) (hkn : ‖k‖=t^3) :
    ‖f k‖≤(C+Real.sqrt 2*M)/t := by
  have ht0 : 0<t := by linarith
  have hpow : 0<t^2 := sq_pos_of_pos ht0
  have hgap : t^2<‖k‖ := by
    rw [hkn]
    nlinarith only [mul_pos (sub_pos.mpr ht) hpow]
  have h := quadrant_axis_decay_comparison ha hpow hC hM hf hbound haxis hkre hkim hgap
  rw [Real.sqrt_sq ht0.le,hkn] at h
  convert h using 1
  field_simp
  ring

/-- A fully quantified uniform decay estimate. All analytic inputs are
explicit here; the actual physical backend discharges them downstream. -/
theorem quadrant_axis_decay_rate {f : ℂ → ℂ} {a C M : ℝ}
    (ha : 1≤a) (hC : 0≤C) (hM : 0≤M)
    (hf : ∀ r R : ℝ, a≤r → DiffContOnCl ℂ f (fourthQuadrantAnnulus r R))
    (hbound : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ → ‖f z‖≤M)
    (haxis : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ →
      (z.re=0 ∨ z.im=0) → ‖f z‖≤C/Real.sqrt ‖z‖)
    {k : ℂ} (hkre : 0≤k.re) (hkim : k.im≤0) (hn : (a+1)^3≤‖k‖) :
    ‖f k‖≤(C+Real.sqrt 2*M)/(‖k‖^(1/3:ℝ)) := by
  let t := ‖k‖^(1/3:ℝ)
  have hn0 : 0<‖k‖ := lt_of_lt_of_le (by positivity : 0<(a+1)^3) hn
  have ht0 : 0<t := Real.rpow_pos_of_pos hn0 _
  have ht3 : t^3=‖k‖ := by
    dsimp [t]
    rw [←Real.rpow_mul_natCast (norm_nonneg k)]
    norm_num
  have hta : a+1≤t := nonnegative_le_real_cube_root (by linarith) (norm_nonneg k) hn
  have ht : 1<t := by linarith
  have hat : a≤t^2 := by nlinarith only [ha,hta,sq_nonneg (t-1)]
  exact quadrant_axis_decay_cubic ht hat hC hM (fun R=>hf (t^2) R hat)
    hbound haxis hkre hkim ht3.symm

end RWZ
