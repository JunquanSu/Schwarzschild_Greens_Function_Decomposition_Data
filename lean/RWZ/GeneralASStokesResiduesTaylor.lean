import RWZ.GeneralASStokesResiduesDensity
import RWZ.GeneralASStokesResiduesCoefficients

namespace RWZ
open PowerSeries Finset

noncomputable def gsrTaylor (f : ℂ → ℂ) : PowerSeries ℂ := mk (miracleJet f)

theorem gsr_taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    gsrTaylor (fun z => f z*g z)=gsrTaylor f*gsrTaylor g := by
  ext n
  simpa only [gsrTaylor,coeff_mk,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using miracle_jet_mul hf hg n

theorem gsr_taylor_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    gsrTaylor (fun z => c*f z)=C ℂ c*gsrTaylor f := by
  ext n
  simpa only [gsrTaylor,coeff_mk,coeff_C_mul] using miracle_jet_const_mul hf c n

theorem gsr_taylor_exp (v : ℝ) :
    gsrTaylor (fun z => Complex.exp ((v:ℂ)*z))=map Complex.ofRealHom (gsrExp v) := by
  ext n
  simp [gsrTaylor,origin_as_residue_exp_jet,gsrExp]

theorem gsr_taylor_polynomial (P : Polynomial ℝ) :
    gsrTaylor (fun z => (P.map Complex.ofRealHom).eval z)=
      map Complex.ofRealHom (P:PowerSeries ℝ) := by
  ext n
  simp [gsrTaylor,origin_as_residue_polynomial_jet]

theorem gsr_taylor_inverse : gsrTaylor (fun z : ℂ => (1+z)⁻¹)=map Complex.ofRealHom gsrInv := by
  ext n
  simp [gsrTaylor,origin_as_residue_inverse_jet,gsrInv]

theorem gsr_actual_k_series (b : ℝ) (N : ℕ) :
    (asOutgoingK b N:PowerSeries ℝ)=gsrSeriesK (asHorizonFactor b N) (asOutgoingC b)
      (asOutgoingAlpha b (N:ℝ)) (asOutgoingBeta b (N:ℝ)) (N:ℝ) N := by
  simp [asOutgoingK,gsrSeriesK]

/-- The horizon Laurent coefficient is extracted from the actual analytic
regularizer, then reduced to a real finite formal coefficient. -/
theorem gsr_one_taylor_coefficient (ell j : ℕ) :
    physicalTaylorCoeff (gsrOneRegular ell) j=Complex.exp (removableASIndex ell:ℂ)*
      ((((removableASIndex ell:ℝ)*(multipoleL ell-2)^2)^2:ℝ):ℂ)*
      ((coeff ℝ j
        (gsrExp (removableASIndex ell:ℝ)*
          (asOutgoingK (multipoleL ell-2) (removableASIndex ell):PowerSeries ℝ)^2*gsrInv):ℝ):ℂ) := by
  let N := removableASIndex ell
  let P := asOutgoingK (multipoleL ell-2) N
  let f : ℂ → ℂ := fun z => Complex.exp ((N:ℂ)*z)
  let g : ℂ → ℂ := fun z => (P.map Complex.ofRealHom).eval z
  let h : ℂ → ℂ := fun z => (1+z)⁻¹
  let a : ℂ := Complex.exp (N:ℂ)*((((N:ℝ)*(multipoleL ell-2)^2)^2:ℝ):ℂ)
  have hf : AnalyticAt ℂ f 0 := by dsimp [f]; fun_prop
  have hg : AnalyticAt ℂ g 0 :=
    (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (P.map Complex.ofRealHom)) 0 (Set.mem_univ _)
  have hh : AnalyticAt ℂ h 0 := origin_as_residue_inverse_has_series.analyticAt
  have heq : gsrOneRegular ell=fun z => a*((f z*g z*g z)*h z) := by
    funext z
    dsimp [gsrOneRegular,a,f,g,h,gsrK,P,N]
    push_cast
    ring
  rw [←miracle_jet_physical,heq]
  change miracleJet (fun z => a*((f z*g z*g z)*h z)) j=_
  rw [←show coeff ℂ j (gsrTaylor (fun z => a*((f z*g z*g z)*h z)))=
    miracleJet (fun z => a*((f z*g z*g z)*h z)) j by simp [gsrTaylor]]
  rw [gsr_taylor_const_mul (f:=fun z => (f z*g z*g z)*h z) (((hf.mul hg).mul hg).mul hh) a,
    gsr_taylor_mul (f:=fun z => f z*g z*g z) (g:=h) ((hf.mul hg).mul hg) hh,
    gsr_taylor_mul (f:=fun z => f z*g z) (g:=g) (hf.mul hg) hg,
    gsr_taylor_mul (f:=f) (g:=g) hf hg]
  dsimp [f,g,h]
  rw [show (N:ℂ)=((N:ℝ):ℂ) by simp,gsr_taylor_exp,gsr_taylor_polynomial,gsr_taylor_inverse]
  simp only [←map_mul,←pow_two,coeff_C_mul,coeff_map]
  simp [a,P,N,pow_two,mul_assoc]


theorem gsr_actual_one_coefficient (ell : ℕ) :
    gsrResidueOne ell=Complex.exp (removableASIndex ell:ℂ)*
      ((((removableASIndex ell:ℝ)*(multipoleL ell-2)^2)^2:ℝ):ℂ)*
      ((coeff ℝ (removableASIndex ell)
        (gsrExp (removableASIndex ell:ℝ)*
          (asOutgoingK (multipoleL ell-2) (removableASIndex ell):PowerSeries ℝ)^2*gsrInv):ℝ):ℂ) :=
  gsr_one_taylor_coefficient ell (removableASIndex ell)

end RWZ
