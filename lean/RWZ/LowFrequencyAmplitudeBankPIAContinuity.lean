import RWZ.LowFrequencyAmplitudeBankPIAConnection

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_actual_PIA_global_state_continuous (p : Parity) (ell : ℕ)
    (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {a : ℝ} (ha : a≠0) (X : ℝ) :
    ContinuousOn (fun ν : ℝ => ContinuedUP.state p ell σ ((a:ℂ)*(ν:ℂ)) X) (Ioi 0) := by
  have hm (ν : ℝ) (hν : ν∈Ioi 0) : (a:ℂ)*(ν:ℂ)∈closedRayDamping σ := by
    refine ⟨?_,mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.ofReal_ne_zero.mpr hν.ne')⟩
    simp [damping,speed,Complex.mul_re,Complex.mul_im]
  exact (ContinuedUP.state_closed_continuous p ell hell hσ X).comp (by fun_prop) hm

theorem low_frequency_amplitude_actual_PIA_direct_continuous (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) :
    ContinuousOn (fun ν => lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y) (Ioi 0) := by
  have hcomp (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
      ContinuousOn (fun ν : ℝ => lowFrequencyAmplitudeOriginRightDirect p ell σ (ν:ℂ) X Y) (Ioi 0) := by
    have hu := (low_frequency_amplitude_actual_PIA_global_state_continuous p ell hell hσ
      (a:=1) one_ne_zero (max X Y)).fst
    have hd := (low_frequency_amplitude_actual_PIA_global_state_continuous p ell hell
      (RightJost.opposite_direction hσ) (a:= -1) (by norm_num) (min X Y)).fst
    simp only [Complex.ofReal_one,one_mul,Complex.ofReal_neg,neg_one_mul] at hu hd
    exact (hd.mul hu).div (by fun_prop) (fun ν hν => mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hν.ne'))
  have he : Continuous (fun ν : ℝ => Complex.exp ((ν:ℂ)*(T:ℂ))) := by fun_prop
  exact (he.continuousOn.mul ((hcomp 1 (Or.inl rfl)).sub (hcomp (-1) (Or.inr rfl)))).div_const _

theorem low_frequency_amplitude_actual_PIA_reflected_continuous (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) :
    ContinuousOn (fun ν => lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y) (Ioi 0) := by
  apply (low_frequency_amplitude_actual_PIA_direct_continuous p ell hell T X Y).neg.congr
  intro ν hν
  exact low_frequency_amplitude_actual_PIA_reflected_jump p ell hell hν T X Y

end RWZ
