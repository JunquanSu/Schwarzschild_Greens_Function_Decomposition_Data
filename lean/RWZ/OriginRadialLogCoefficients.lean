import RWZ.OriginRadialLogBase

namespace RWZ.OriginRadialLog
open Set Filter Complex FormalMultilinearSeries Finset
open scoped Topology

theorem denominator_jet_formula (L : ℝ) (ν : ℂ) (n : ℕ) :
    miracleJet (denominator L ν) n=
      ∑j∈range (n+1),((if j=1 then (1:ℂ) else 0)-(if j=0 then (1:ℂ) else 0))*
        (∑k∈range (n-j+1),originRegularCoeff L ν k*originRegularCoeff L ν (n-j-k)) := by
  have ha := origin_regular_sum_analytic L ν 0 (by simp)
  have hs (m : ℕ) : miracleJet (fun z=>originRegularSum L ν z^2) m=
      ∑k∈range (m+1),originRegularCoeff L ν k*originRegularCoeff L ν (m-k) := by
    simpa only [pow_two,actual_regular_jets] using miracle_jet_mul ha ha m
  have hl (m : ℕ) : miracleJet (fun z : ℂ=>z-1) m=
      (if m=1 then (1:ℂ) else 0)-(if m=0 then (1:ℂ) else 0) := by
    simpa only [miracle_jet_id,constant_jet] using
      (miracle_jet_sub (f:=fun z : ℂ=>z) (g:=fun _ : ℂ=>(1:ℂ)) analyticAt_id analyticAt_const m)
  unfold denominator
  calc
    _ = ∑j∈range (n+1),miracleJet (fun z : ℂ=>z-1) j*
        miracleJet (fun z=>originRegularSum L ν z^2) (n-j) :=
      miracle_jet_mul (f:=fun z : ℂ=>z-1) (g:=fun z=>originRegularSum L ν z^2)
        (analyticAt_id.sub analyticAt_const) (ha.pow 2) n
    _ = _ := sum_congr rfl (fun j _=>by rw [hl,hs])

theorem regularizer_jet_zero (L : ℝ) (ν : ℂ) : miracleJet (regularizer L ν) 0= -1 := by
  simp [miracleJet,regularizer_zero]

theorem regularizer_jet_one (L : ℝ) (ν : ℂ) :
    miracleJet (regularizer L ν) 1=(7-2*(L:ℂ))/5 := by
  have h := actual_inverse_jet_relation L ν 1
  norm_num [denominator_jet_formula,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_regular_coeff_one,regularizer_jet_zero] at h
  linear_combination -h

theorem regularizer_jet_two (L : ℝ) (ν : ℂ) :
    miracleJet (regularizer L ν) 2=(-78+66*(L:ℂ)-13*(L:ℂ)^2)/150 := by
  have h := actual_inverse_jet_relation L ν 2
  norm_num [denominator_jet_formula,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_regular_coeff_one,origin_regular_coeff_two,
    regularizer_jet_zero,regularizer_jet_one] at h
  linear_combination -h

theorem regularizer_jet_three (L : ℝ) (ν : ℂ) :
    miracleJet (regularizer L ν) 3=(594-1602*(L:ℂ)+1097*(L:ℂ)^2-214*(L:ℂ)^3)/15750 := by
  have h := actual_inverse_jet_relation L ν 3
  norm_num [denominator_jet_formula,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_regular_coeff_one,origin_regular_coeff_two,origin_regular_coeff_three,
    regularizer_jet_zero,regularizer_jet_one,regularizer_jet_two] at h
  linear_combination -h

/-- Actual derivative/factorial of the actual reciprocal regularizer.
This is the residue needed by the later reduction-of-order construction. -/
theorem actual_log_coefficient (L : ℝ) (ν : ℂ) :
    miracleJet (regularizer L ν) 4=ν^2/16-(L:ℂ)^2*((L:ℂ)-2)^2/576 := by
  have h := actual_inverse_jet_relation L ν 4
  norm_num [denominator_jet_formula,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_regular_coeff_one,origin_regular_coeff_two,
    origin_regular_coeff_three,origin_regular_coeff_four,
    regularizer_jet_zero,regularizer_jet_one,regularizer_jet_two,regularizer_jet_three] at h
  linear_combination -h

end RWZ.OriginRadialLog
