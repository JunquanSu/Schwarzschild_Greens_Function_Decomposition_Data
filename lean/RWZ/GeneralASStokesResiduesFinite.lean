import RWZ.GeneralASStokesResiduesJets

namespace RWZ
open PowerSeries Finset

noncomputable def gsrSeriesK (d c α β v : ℝ) (N : ℕ) : PowerSeries ℝ :=
  C ℝ d*(X+C ℝ c)*(asExpTrunc v (N-1):PowerSeries ℝ)+C ℝ α*X^N+C ℝ β*X^(N+1)

/-- Finite jet extraction from the actual truncated exponential shape. -/
theorem gsr_k_jet (d c α β v : ℝ) (N : ℕ) (hN : 0<N) :
    gsrJetsEq N (gsrSeriesK d c α β v N)
      ((C ℝ d*(X+C ℝ c))*gsrExp (-v)+
        C ℝ (α-d*c*((-v)^N/(N.factorial:ℝ)))*X^N) := by
  let A : PowerSeries ℝ := C ℝ d*(X+C ℝ c)
  have h0 : coeff ℝ 0 A=d*c := by simp [A,coeff_zero_eq_constantCoeff]
  have hb := gsr_jets_mul (gsr_jets_refl N A) (gsr_exp_trunc_jets v N hN)
  have hs := gsr_jets_shift_constant N A
  have hz := gsr_jets_high_zero (show N<N+1 by omega)
  intro j hj
  have hb' := hb j hj
  have hs' := hs j hj
  have hz' := hz j hj
  rw [show A*((asExpTrunc v (N-1):PowerSeries ℝ)+C ℝ ((-v)^N/(N.factorial:ℝ))*X^N)=
      A*(asExpTrunc v (N-1):PowerSeries ℝ)+C ℝ ((-v)^N/(N.factorial:ℝ))*(A*X^N) by ring] at hb'
  simp only [map_add,coeff_C_mul] at hb' hs' hz' ⊢
  rw [h0] at hs'
  simp only [gsrSeriesK,map_add,coeff_C_mul,hz',map_zero,mul_zero,add_zero]
  change coeff ℝ j (A*(asExpTrunc v (N-1):PowerSeries ℝ))+α*coeff ℝ j (X^N)=_
  rw [hb',hs']
  ring

/-- Cancellation uses the proved exponential inverse, rather than a
proposed residue equality. -/
theorem gsr_k_square_jet (d c α β v : ℝ) (N : ℕ) (hN : 0<N) :
    gsrJetsEq N (gsrExp v*(gsrSeriesK d c α β v N)^2)
      (gsrExp (-v)*(C ℝ d*(X+C ℝ c))^2+
        C ℝ (2*d*c*(α-d*c*((-v)^N/(N.factorial:ℝ))))*X^N) := by
  let A : PowerSeries ℝ := C ℝ d*(X+C ℝ c)
  let a : ℝ := α-d*c*((-v)^N/(N.factorial:ℝ))
  have hk := gsr_k_jet d c α β v N hN
  have hsq := gsr_jets_mul hk hk
  rw [←pow_two,←pow_two] at hsq
  have hh := gsr_square_high_jets N hN (A*gsrExp (-v)) a
  have h0 : coeff ℝ 0 (A*gsrExp (-v))=d*c := by
    simp [A,gsrExp,coeff_zero_eq_constantCoeff]
  rw [h0] at hh
  have hcomp : gsrJetsEq N ((gsrSeriesK d c α β v N)^2)
      ((A*gsrExp (-v))^2+C ℝ (2*a*(d*c))*X^N) := by
    intro j hj
    exact (hsq j hj).trans (hh j hj)
  have he := gsr_jets_mul (gsr_jets_refl N (gsrExp v)) hcomp
  have hs := gsr_jets_shift_constant N (gsrExp v)
  have he0 : coeff ℝ 0 (gsrExp v)=1 := by simp [gsrExp]
  rw [he0] at hs
  have hcancel : gsrExp v*(A*gsrExp (-v))^2=gsrExp (-v)*A^2 := by
    calc
      _ = (gsrExp v*gsrExp (-v))*(gsrExp (-v)*A^2) := by ring
      _ = _ := by rw [gsr_exp_inverse,one_mul]
  intro j hj
  have he' := he j hj
  have hs' := hs j hj
  rw [mul_add,hcancel,show gsrExp v*(C ℝ (2*a*(d*c))*X^N)=
    C ℝ (2*a*(d*c))*(gsrExp v*X^N) by ring] at he'
  simp only [map_add,coeff_C_mul] at he' ⊢
  simp only [map_one,one_mul] at hs'
  rw [hs'] at he'
  convert he' using 1 <;> dsimp [A,a] <;> ring

/-- Exact polynomial division of the low-degree rational prefactor. -/
theorem gsr_quadratic_inverse (c : ℝ) :
    (X+C ℝ c)^2*gsrInv=X+C ℝ (2*c-1)+C ℝ ((c-1)^2)*gsrInv := by
  have hi := gsr_inv_identity
  calc
    _ = (X+C ℝ (2*c-1))*((1+X)*gsrInv)+C ℝ ((c-1)^2)*gsrInv := by
      simp only [map_sub,map_mul,map_ofNat,map_one,map_pow]
      ring
    _ = _ := by rw [hi,mul_one]

end RWZ
