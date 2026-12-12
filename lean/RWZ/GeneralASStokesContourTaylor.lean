import RWZ.GeneralASStokesContourParameters
import RWZ.GeneralASStokesResidues

namespace RWZ
open Set Filter PowerSeries
open scoped Topology
set_option maxHeartbeats 1600000

noncomputable def gascOneQuotient (f:ℂ→ℂ) (z:ℂ) : ℂ := f (1+z)/(1+z)

/-- Local coefficient recurrence for division by 1+z. It will identify
the Cauchy recurrence with the actual local Laurent regularizer. -/
theorem gasc_one_quotient_coeff_succ (f:ℂ→ℂ) (hf:AnalyticAt ℂ f 1) (n:ℕ) :
    miracleJet (gascOneQuotient f) (n+1)+miracleJet (gascOneQuotient f) n=
      iteratedDeriv (n+1) f 1/((n+1).factorial:ℂ) := by
  have hF : AnalyticAt ℂ (fun z:ℂ => f (1+z)) 0 :=
    hf.comp_of_eq (f:=fun z:ℂ => 1+z) (x:=(0:ℂ)) (analyticAt_const.add analyticAt_id) (by simp)
  have hm : gsrTaylor (gascOneQuotient f)=
      gsrTaylor (fun z:ℂ => f (1+z))*PowerSeries.map Complex.ofRealHom gsrInv := by
    have hh := gsr_taylor_mul hF origin_as_residue_inverse_has_series.analyticAt
    rw [gsr_taylor_inverse] at hh
    simpa only [gascOneQuotient,div_eq_mul_inv] using hh
  have hi : ((1+X):PowerSeries ℂ)*PowerSeries.map Complex.ofRealHom gsrInv=1 := by
    have hh := congrArg (PowerSeries.map Complex.ofRealHom) gsr_inv_identity
    simpa only [map_mul,map_add,map_one,map_X] using hh
  have he : ((1+X):PowerSeries ℂ)*gsrTaylor (gascOneQuotient f)=gsrTaylor (fun z:ℂ => f (1+z)) := by
    rw [hm]
    calc
      _ = gsrTaylor (fun z:ℂ => f (1+z))*(((1+X):PowerSeries ℂ)*PowerSeries.map Complex.ofRealHom gsrInv) := by ring
      _ = _ := by rw [hi,mul_one]
  have hh := congrArg (fun A:PowerSeries ℂ => coeff ℂ (n+1) A) he
  simp only [add_mul,one_mul,map_add,coeff_succ_X_mul] at hh
  simp only [gsrTaylor,coeff_mk] at hh
  change miracleJet (gascOneQuotient f) (n+1)+miracleJet (gascOneQuotient f) n=
    miracleJet (fun z:ℂ => f (1+z)) (n+1) at hh
  simpa only [miracleJet,iteratedDeriv_comp_const_add,add_zero] using hh

theorem gasc_one_quotient_coeff_zero (f:ℂ→ℂ) :
    miracleJet (gascOneQuotient f) 0=f 1 := by
  simp [miracleJet,gascOneQuotient]

end RWZ
