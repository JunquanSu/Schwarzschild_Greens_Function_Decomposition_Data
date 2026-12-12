import RWZ.NegativeRadialContinuation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace RWZ.NegativeRadialEnergy
open Set Filter Complex
open scoped Topology

noncomputable def jacobian (r : ℝ) : ℝ := r/(r-1)
noncomputable def potential (L r : ℝ) : ℝ := NegativeRadialJost.realPotential L r
noncomputable def current (h f : ℝ→ℂ) (r : ℝ) : ℝ := (starRingEnd ℂ (h r)*f r).re

theorem jacobian_positive {r : ℝ} (hr : r<0) : 0<jacobian r :=
  div_pos_of_neg_of_neg hr (by linarith)

theorem potential_positive {L r : ℝ} (hL : 0≤L) (hr : r<0) : 0<potential L r :=
  NegativeRadialJost.actual_negative_potential_positive hL hr

theorem actual_potential_dictionary (L r : ℝ) : complexRWPotential L (r:ℂ)=(potential L r:ℂ) :=
  NegativeRadialJost.actual_real_potential L r

/-- Weighted radial current: the positive tortoise Jacobian is retained. -/
theorem current_hasDeriv {h f : ℝ→ℂ} {r a b : ℝ}
    (hh : HasDerivAt h ((a:ℂ)*f r) r)
    (hf : HasDerivAt f ((a:ℂ)*(b:ℂ)*h r) r) :
    HasDerivAt (current h f) (a*(Complex.normSq (f r)+b*Complex.normSq (h r))) r := by
  have hc : HasDerivAt (fun t=>starRingEnd ℂ (h t)) (starRingEnd ℂ ((a:ℂ)*f r)) r :=
    (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt r hh
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hc.mul hf)
  apply hd.congr_deriv
  have he : starRingEnd ℂ ((a:ℂ)*f r)*f r+starRingEnd ℂ (h r)*((a:ℂ)*(b:ℂ)*h r)=
      (a:ℂ)*((Complex.normSq (f r):ℂ)+(b:ℂ)*(Complex.normSq (h r):ℂ)) := by
    rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self]
    simp only [map_mul,Complex.conj_ofReal]
    ring
  rw [he]
  simp [Complex.mul_re,Complex.add_re]

theorem current_tendsto_zero {h f : ℝ→ℂ} {l : Filter ℝ}
    (hh : Tendsto h l (𝓝 0)) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (current h f) l (𝓝 0) := by
  have hc := (Complex.continuous_conj.tendsto 0).comp hh
  have hd := hc.mul hf
  simpa [current] using (Complex.continuous_re.tendsto 0).comp (by simpa using hd)

end RWZ.NegativeRadialEnergy
