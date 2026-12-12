import RWZ.GeneralASStokesResiduesFinite

namespace RWZ
open PowerSeries Finset

/-- Every input and range in this finite exponential convolution is explicit. -/
theorem gsr_exp_inv_coeff (v : ℝ) (N : ℕ) :
    coeff ℝ N (gsrExp (-v)*gsrInv)=
      (-1:ℝ)^N*∑ j ∈ range (N+1), v^j/(j.factorial:ℝ) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjN : j≤N := by have := mem_range.mp hj; omega
  simp only [gsrExp,gsrInv,coeff_mk]
  calc
    _ = ((-1:ℝ)^j*(-1:ℝ)^(N-j))*(v^j/(j.factorial:ℝ)) := by rw [neg_pow]; ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le hjN]

theorem gsr_last_exp_term (N : ℕ) (hN : 0<N) :
    (N:ℝ)^(N-1)/((N-1).factorial:ℝ)=(N:ℝ)^N/(N.factorial:ℝ) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have he : N=(N-1)+1 := by omega
  conv_rhs => rw [he,Nat.factorial_succ,pow_succ]
  push_cast
  have hcast : ((N-1:ℕ):ℝ)+1=(N:ℝ) := by exact_mod_cast (show N-1+1=N by omega)
  rw [hcast]
  field_simp
  <;> ring

theorem gsr_exp_previous (N : ℕ) (hN : 0<N) (he : Even N) :
    coeff ℝ (N-1) (gsrExp (-(N:ℝ)))= -((N:ℝ)^N/(N.factorial:ℝ)) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hpow : (-(N:ℝ))^(N-1) = -(N:ℝ)^(N-1) := by
    have hodd : Odd (N-1) := Nat.Even.sub_odd (by omega) he (by decide : Odd 1)
    exact hodd.neg_pow _
  simp only [gsrExp,coeff_mk,hpow,neg_div]
  rw [gsr_last_exp_term N hN]

theorem gsr_exp_sum_split (N : ℕ) (hN : 2≤N) :
    (∑ j ∈ range (N+1), (N:ℝ)^j/(j.factorial:ℝ))=
      ghcExpSum N+2*((N:ℝ)^N/(N.factorial:ℝ)) := by
  have hs : N+1=(N-1)+1+1 := by omega
  rw [hs,sum_range_succ,sum_range_succ]
  rw [gsr_last_exp_term N (by omega),show N-1+1=N by omega]
  dsimp [ghcExpSum,ghcExpTerm]
  ring

theorem gsr_base_coefficient (c : ℝ) (N : ℕ) (hN : 2≤N) (he : Even N) :
    coeff ℝ N (gsrExp (-(N:ℝ))*(X+C ℝ c)^2*gsrInv)=
      (c-1)^2*ghcExpSum N+2*c*(c-1)*((N:ℝ)^N/(N.factorial:ℝ)) := by
  rw [mul_assoc,gsr_quadratic_inverse,mul_add,mul_add]
  simp only [map_add]
  have hx : coeff ℝ N (gsrExp (-(N:ℝ))*X)=
      coeff ℝ (N-1) (gsrExp (-(N:ℝ))) := by
    simpa only [pow_one,show N-1+1=N by omega] using
      coeff_mul_X_pow (gsrExp (-(N:ℝ))) 1 (N-1)
  rw [hx,gsr_exp_previous N (by omega) he]
  rw [mul_comm _ (C ℝ (2*c-1)),coeff_C_mul,
    show gsrExp (-(N:ℝ))*(C ℝ ((c-1)^2)*gsrInv)=
      C ℝ ((c-1)^2)*(gsrExp (-(N:ℝ))*gsrInv) by ring,coeff_C_mul]
  rw [gsr_exp_inv_coeff,he.neg_one_pow,one_mul,gsr_exp_sum_split N hN]
  simp only [gsrExp,coeff_mk,he.neg_pow]
  ring

theorem gsr_finite_coefficient (d c α β : ℝ) (N : ℕ) (hN : 2≤N) (he : Even N) :
    coeff ℝ N (gsrExp (N:ℝ)*(gsrSeriesK d c α β (N:ℝ) N)^2*gsrInv)=
      d^2*(c-1)^2*ghcExpSum N+
        2*d*c*(α-d*((N:ℝ)^N/(N.factorial:ℝ))) := by
  have hk := gsr_k_square_jet d c α β (N:ℝ) N (by omega)
  have hki := gsr_jets_mul hk (gsr_jets_refl N gsrInv)
  have hs := gsr_jets_shift_constant N gsrInv
  have hc := hki N le_rfl
  have hz : coeff ℝ N (gsrInv*X^N)=1 := by
    simpa [gsrInv] using (coeff_mul_X_pow gsrInv N 0)
  rw [add_mul,map_add,show gsrExp (-(N:ℝ))*(C ℝ d*(X+C ℝ c))^2*gsrInv=
    C ℝ (d^2)*(gsrExp (-(N:ℝ))*(X+C ℝ c)^2*gsrInv) by simp only [map_pow]; ring,
    coeff_C_mul,gsr_base_coefficient c N hN he,
    show C ℝ (2*d*c*(α-d*c*((-(N:ℝ))^N/(N.factorial:ℝ))))*X^N*gsrInv=
      C ℝ (2*d*c*(α-d*c*((-(N:ℝ))^N/(N.factorial:ℝ))))*(gsrInv*X^N) by ring,
    coeff_C_mul,hz] at hc
  simp only [he.neg_pow,mul_one] at hc
  exact hc.trans (by ring)

end RWZ
