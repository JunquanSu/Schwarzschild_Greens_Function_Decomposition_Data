import RWZ.NIADensityDomain
import RWZ.PhysicalIncidenceCanonical

namespace RWZ
open Real Complex Set Filter GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

/-- The actual strict-damping paths approach RIGHT and LEFT in k=i*s,
respectively. This labels the banks by frequency geometry, not by a sign
assigned after the Wronskian calculation. -/
theorem nia_density_frequency_sides (ν : ℝ) (n : ℕ) :
    0 < (Complex.I*strictApproach 1 (-(ν:ℂ)) n).re ∧
      (Complex.I*strictApproach (-1) (-(ν:ℂ)) n).re < 0 := by
  rw [frequency_approach_real,frequency_approach_real]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_im,Complex.ofReal_im,
    zero_mul,one_mul,neg_zero,sub_zero,zero_add,neg_one_mul]
  constructor
  · positivity
  · exact neg_neg_of_pos (by positivity)

theorem nia_density_actual_bank_limits (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    Tendsto (fun n => ContinuedUP.state p ell 1 (strictApproach 1 (-(ν:ℂ)) n) X) atTop
      (𝓝 (ContinuedUP.state p ell 1 (-(ν:ℂ)) X)) ∧
    Tendsto (fun n => ContinuedUP.state p ell (-1) (strictApproach (-1) (-(ν:ℂ)) n) X) atTop
      (𝓝 (ContinuedUP.state p ell (-1) (-(ν:ℂ)) X)) := by
  have hs : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd (σ : ℝ) : 0 ≤ (damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  exact ⟨ContinuedUP.state_strictApproach_limit p ell hell (Or.inl rfl) hs (hd 1) X,
    ContinuedUP.state_strictApproach_limit p ell hell (Or.inr rfl) hs (hd (-1)) X⟩

/-- Actual full W has its correct lateral value at a generic nonresonant
NIA point. Ordinary canonical continuity is consumed from Locke's proved
primitive-series/entire-propagator result, not a physical incidence bound. -/
theorem nia_density_fullW_lateral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (hn : HorizonNonresonant (-(ν:ℂ)))
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun n => ContinuedUP.fullW p ell hell σ (strictApproach σ (-(ν:ℂ)) n)) atTop
      (𝓝 (ContinuedUP.fullW p ell hell σ (-(ν:ℂ)))) := by
  have ha := strict_approach_tendsto σ (-(ν:ℂ))
  have hH := PhysicalIncidence.H_rows_continuous p ell hell 0 hn
  have hU := ContinuedUP.state_strictApproach_limit p ell hell hσ
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
    (by simp [damping,speed,Complex.mul_re]) 0
  have hu0 := (continuous_fst.tendsto _).comp hU
  have hu1 := (continuous_snd.tendsto _).comp hU
  have ht := ((hH.1.tendsto.comp ha).mul hu1).sub (hu0.mul (hH.2.tendsto.comp ha))
  have he (s : ℂ) := ContinuedUP.fullW_at p ell hell σ s 0
  simp only [wronskian] at he
  simpa only [he,ContinuedUP.value,ContinuedUP.first] using ht

theorem nia_density_green_lateral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (hn : HorizonNonresonant (-(ν:ℂ)))
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hW : ContinuedUP.fullW p ell hell σ (-(ν:ℂ)) ≠ 0) (X Y : ℝ) :
    Tendsto (fun n => ContinuedUP.green p ell hell σ (strictApproach σ (-(ν:ℂ)) n) X Y) atTop
      (𝓝 (ContinuedUP.green p ell hell σ (-(ν:ℂ)) X Y)) := by
  have hH := (PhysicalIncidence.H_rows_continuous p ell hell (min X Y) hn).1.tendsto.comp
    (strict_approach_tendsto σ (-(ν:ℂ)))
  have hU := (continuous_fst.tendsto _).comp (ContinuedUP.state_strictApproach_limit p ell hell hσ
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
    (by simp [damping,speed,Complex.mul_re]) (max X Y))
  have ht := (hH.mul hU).div (nia_density_fullW_lateral p ell hell hν hn σ hσ) hW
  simpa only [ContinuedUP.green_quotient,ContinuedUP.value] using ht

end RWZ
