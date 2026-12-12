import RWZ.HorizonObstructionLeaverUnit
import RWZ.HorizonObstructionLeaverGauge
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

namespace RWZ.HorizonObstructionLeaver
open PowerSeries Filter
open scoped Topology

noncomputable def scalarExpansion (A : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => coeff ℂ n A)

@[simp] theorem scalarExpansion_coeff (A : PowerSeries ℂ) (n : ℕ) :
    (scalarExpansion A).coeff n=coeff ℂ n A := by simp [scalarExpansion]

theorem expansion_of_coeff {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {A : PowerSeries ℂ} (hf : HasFPowerSeriesAt f p 0)
    (hc : ∀ n,p.coeff n=coeff ℂ n A) : HasFPowerSeriesAt f (scalarExpansion A) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  simpa only [scalarExpansion_coeff,hc] using hasFPowerSeriesAt_iff.mp hf

theorem exists_scalar_expansion {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ A : PowerSeries ℂ,HasFPowerSeriesAt f (scalarExpansion A) 0 := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨mk p.coeff,expansion_of_coeff hp ?_⟩
  intro n
  simp

theorem derivative_expansion {f : ℂ → ℂ} {A : PowerSeries ℂ}
    (hf : HasFPowerSeriesAt f (scalarExpansion A) 0) :
    HasFPowerSeriesAt (deriv f) (scalarExpansion (derivative ℂ A)) 0 := by
  obtain ⟨r,hr⟩ := hf
  let ev := ContinuousLinearMap.apply ℂ ℂ (1:ℂ)
  let p := ev.compFormalMultilinearSeries (scalarExpansion A).derivSeries
  have hd : HasFPowerSeriesAt (deriv f) p 0 :=
    ⟨r,ev.comp_hasFPowerSeriesOnBall hr.fderiv⟩
  apply expansion_of_coeff hd
  intro n
  change (scalarExpansion A).derivSeries.coeff n 1=coeff ℂ n (derivative ℂ A)
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  simp only [scalarExpansion_coeff,coeff_derivative,nsmul_eq_mul]
  push_cast
  ring

theorem add_expansion {f g : ℂ → ℂ} {A B : PowerSeries ℂ}
    (hf : HasFPowerSeriesAt f (scalarExpansion A) 0)
    (hg : HasFPowerSeriesAt g (scalarExpansion B) 0) :
    HasFPowerSeriesAt (fun z => f z+g z) (scalarExpansion (A+B)) 0 := by
  apply expansion_of_coeff (hf.add hg)
  intro n
  change (scalarExpansion A).coeff n+(scalarExpansion B).coeff n=coeff ℂ n (A+B)
  simp

theorem sub_expansion {f g : ℂ → ℂ} {A B : PowerSeries ℂ}
    (hf : HasFPowerSeriesAt f (scalarExpansion A) 0)
    (hg : HasFPowerSeriesAt g (scalarExpansion B) 0) :
    HasFPowerSeriesAt (fun z => f z-g z) (scalarExpansion (A-B)) 0 := by
  apply expansion_of_coeff (hf.sub hg)
  intro n
  change (scalarExpansion A).coeff n-(scalarExpansion B).coeff n=coeff ℂ n (A-B)
  simp

theorem scale_expansion (c : ℂ) {f : ℂ → ℂ} {A : PowerSeries ℂ}
    (hf : HasFPowerSeriesAt f (scalarExpansion A) 0) :
    HasFPowerSeriesAt (fun z => c*f z) (scalarExpansion (C ℂ c*A)) 0 := by
  apply expansion_of_coeff (hf.const_smul (c:=c))
  intro n
  change c*(scalarExpansion A).coeff n=coeff ℂ n (C ℂ c*A)
  simp

theorem X_expansion {f : ℂ → ℂ} {A : PowerSeries ℂ}
    (hf : HasFPowerSeriesAt f (scalarExpansion A) 0) :
    HasFPowerSeriesAt (fun z => z*f z) (scalarExpansion (X*A)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [hasFPowerSeriesAt_iff.mp hf] with z hz
  have h : HasSum (fun n => z^n*coeff ℂ n A) (f z) := by
    simpa only [scalarExpansion_coeff,smul_eq_mul,zero_add] using hz
  have hs : HasSum (fun n => z^(n+1)*coeff ℂ (n+1) (X*A)) (z*f z) := by
    convert h.mul_left z using 1
    funext n
    rw [coeff_succ_X_mul,pow_succ]
    ring
  have hs' : HasSum (fun n => z^(n+1)*coeff ℂ (n+1) (X*A))
      (z*f z-∑ i∈Finset.range 1,z^i*coeff ℂ i (X*A)) := by simpa using hs
  have hh := (hasSum_nat_add_iff' 1).mp hs'
  simpa only [scalarExpansion_coeff,smul_eq_mul,zero_add] using hh

theorem euler_expansion {f : ℂ → ℂ} {A : PowerSeries ℂ}
    (hf : HasFPowerSeriesAt f (scalarExpansion A) 0) :
    HasFPowerSeriesAt (fun z => z*deriv f z) (scalarExpansion (physicalEuler A)) 0 :=
  X_expansion (derivative_expansion hf)

theorem operator_expansion {f : ℂ → ℂ} {A : PowerSeries ℂ}
    (L : ℝ) (N : ℕ) (hf : HasFPowerSeriesAt f (scalarExpansion A) 0) :
    HasFPowerSeriesAt (fun z => leaverOperator L N z (f z) (deriv f z) (deriv (deriv f) z))
      (scalarExpansion (seriesOperator L N A)) 0 := by
  have hd := derivative_expansion hf
  have he := euler_expansion hf
  have hed := euler_expansion hd
  have h1 := sub_expansion hed (scale_expansion 2 (X_expansion hed))
  have h2 := add_expansion h1 (X_expansion (X_expansion hed))
  have h3 := add_expansion h2 (scale_expansion (1-(N:ℂ)) hd)
  have h4 := add_expansion h3 (scale_expansion (4*(N:ℂ)-4) he)
  have h5 := add_expansion h4 (scale_expansion (3-2*(N:ℂ)) (X_expansion he))
  have h6 := add_expansion h5 (scale_expansion (-2*(N:ℂ)^2+2*(N:ℂ)-(L:ℂ)+3) hf)
  have h := add_expansion h6 (scale_expansion ((N:ℂ)^2-2*(N:ℂ)-3) (X_expansion hf))
  convert h using 1
  · funext z
    unfold leaverOperator
    ring
  · simp only [seriesOperator,pow_two,mul_assoc]

theorem formal_operator_of_analytic_ode {f : ℂ → ℂ} {A : PowerSeries ℂ}
    (L : ℝ) (N : ℕ) (hf : HasFPowerSeriesAt f (scalarExpansion A) 0)
    (hODE : ∀ᶠ z in 𝓝 (0:ℂ),leaverOperator L N z (f z) (deriv f z) (deriv (deriv f) z)=0) :
    seriesOperator L N A=0 := by
  have h := (operator_expansion L N hf).eq_zero_of_eventually hODE
  ext n
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h
  simpa using hc

end RWZ.HorizonObstructionLeaver
