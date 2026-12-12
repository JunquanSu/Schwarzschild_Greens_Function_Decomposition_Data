import RWZ.ExteriorMatchingEndpointTransfer

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Finite-window uniqueness. Unlike the older whole-line interface,
the candidate solution is required to satisfy the ODE ONLY on the
actual comparison interval. No extension of an unknown solution. -/
theorem interval_zero_state (k : ℂ) {w : ℝ → ℂ} (hw : Continuous w)
    {q p : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hq : ∀ t ∈ Icc 0 T, HasDerivAt q (k*p t) t)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (k*q t+w t*q t) t)
    (hq0 : q 0 = 0) (hp0 : p 0 = 0) : q T = 0 ∧ p T = 0 := by
  let E := fun t => horizonLowerEnergy (q t) (p t)
  let D := fun t => horizonLowerEnergyDerivative k (w t) (q t) (p t)
  let c := fun t => 2*|k.re|+‖w t‖
  let P := fun t => 2*|k.re| * t+∫ u in (0:ℝ)..t, ‖w u‖
  let F := fun t => Real.exp (-P t)*E t
  let G := fun t => Real.exp (-P t)*(D t-c t*E t)
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt E (D t) t :=
    horizon_lower_energy_hasDerivAt (hq t ht) (hp t ht)
  have hP (t : ℝ) : HasDerivAt P (c t) t := by
    simpa only [P,c,mul_one,id_eq] using ((hasDerivAt_id t).const_mul (2*|k.re|)).add
      (hw.norm.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt F (G t) t := by
    convert ((hP t).neg.exp).mul (hE t ht) using 1
    dsimp [F,G]
    ring
  have hG (t : ℝ) : G t ≤ 0 := by
    have hb := (le_abs_self (D t)).trans (horizon_lower_energy_derivative_bound k (w t) (q t) (p t))
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hb)
  have hanti : AntitoneOn F (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt) (fun t _ => hG t)
  have hle := hanti (show (0:ℝ) ∈ Icc 0 T by exact ⟨le_refl 0,hT⟩)
    (show T ∈ Icc 0 T by exact ⟨hT,le_refl T⟩) hT
  have hF0 : F 0 = 0 := by simp [F,E,horizonLowerEnergy,hq0,hp0]
  rw [hF0] at hle
  dsimp only [F] at hle
  have hEnon : E T ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  dsimp only [E,horizonLowerEnergy] at hEnon
  exact ⟨Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (q T),Complex.normSq_nonneg (p T)]),
    Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (q T),Complex.normSq_nonneg (p T)])⟩

theorem interval_state_unique (k : ℂ) {w : ℝ → ℂ} (hw : Continuous w)
    {q p f g : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hq : ∀ t ∈ Icc 0 T, HasDerivAt q (k*p t) t)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (k*q t+w t*q t) t)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (k*g t) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (k*f t+w t*f t) t)
    (hi : q 0 = f 0 ∧ p 0 = g 0) : q T = f T ∧ p T = g T := by
  have hq' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun u => q u-f u) (k*(p t-g t)) t := by
    convert (hq t ht).sub (hf t ht) using 1
    ring
  have hp' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun u => p u-g u)
      (k*(q t-f t)+w t*(q t-f t)) t := by
    convert (hp t ht).sub (hg t ht) using 1
    ring
  have he := interval_zero_state k hw hT hq' hp' (sub_eq_zero.mpr hi.1) (sub_eq_zero.mpr hi.2)
  exact ⟨sub_eq_zero.mp he.1,sub_eq_zero.mp he.2⟩

end RWZ.ExteriorMatchingEndpoint
