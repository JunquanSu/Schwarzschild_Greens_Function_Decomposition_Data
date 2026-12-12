import RWZ.GeneralASStokesContourStokes
import RWZ.GeneralASStokesResidues

namespace RWZ
open Set Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 1800000

theorem gasc_circle_one_regular {z:ℂ} (hz:z∈sphere (0:ℂ) 2) : z-1≠0 := by
  intro he
  have he' : z=1 := by linear_combination he
  rw [he'] at hz
  norm_num [mem_sphere,dist_zero_right] at hz

/-- Higher-pole Cauchy formula on the ACTUAL enclosing circle. The
entire numerator is differentiated by ordinary quotient calculus and the
integral of a derivative vanishes; no residue theorem is a premise. -/
theorem gasc_circle_high_cauchy (n:ℕ) (f:ℂ→ℂ) (hf:Differentiable ℂ f) :
    (∮ z in C((0:ℂ),2),f z/(z-1)^(n+1))=
      2*Real.pi*Complex.I*(iteratedDeriv n f 1/(n.factorial:ℂ)) := by
  induction n generalizing f with
  | zero =>
    simpa only [Nat.zero_add,pow_one,smul_eq_mul,inv_mul_eq_div,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using
      hf.differentiableOn.circleIntegral_sub_inv_smul (c:=(0:ℂ)) (R:=2) (w:=(1:ℂ))
        (by norm_num [mem_ball,dist_zero_right])
  | succ n ih =>
    let a := fun z:ℂ => deriv f z/(z-1)^(n+1)
    let b := fun z:ℂ => f z/(z-1)^(n+2)
    have hdf : Differentiable ℂ (deriv f) := fun z => (hf.analyticAt z).deriv.differentiableAt
    have ha : CircleIntegrable a 0 2 :=
      (hdf.continuous.continuousOn.div ((continuous_id.sub continuous_const).pow _).continuousOn
        (fun z hz => pow_ne_zero _ (gasc_circle_one_regular hz))).circleIntegrable (by norm_num)
    have hb : CircleIntegrable b 0 2 :=
      (hf.continuous.continuousOn.div ((continuous_id.sub continuous_const).pow _).continuousOn
        (fun z hz => pow_ne_zero _ (gasc_circle_one_regular hz))).circleIntegrable (by norm_num)
    have hd (z:ℂ) (hz:z∈sphere (0:ℂ) 2) :
        HasDerivAt (fun y:ℂ => f y/(y-1)^(n+1))
          (a z-((n+1:ℕ):ℂ)*b z) z := by
      have ht := gasc_circle_one_regular hz
      convert (hf z).hasDerivAt.div (((hasDerivAt_id z).sub_const 1).pow (n+1)) (pow_ne_zero _ ht) using 1
      dsimp [a,b]
      simp only [pow_succ]
      field_simp [ht]
      <;> ring
    have hzero := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (c:=(0:ℂ)) (R:=2)
      (by norm_num) (fun z hz => (hd z hz).hasDerivWithinAt)
    have hlin : (∮ z in C((0:ℂ),2),a z)-((n+1:ℕ):ℂ)*(∮ z in C((0:ℂ),2),b z)=0 := by
      have hm := circleIntegral.integral_const_mul (((n+1:ℕ):ℂ)) b (0:ℂ) 2
      have hbc : CircleIntegrable (fun z:ℂ => (((n+1:ℕ):ℂ))*b z) 0 2 :=
        (continuousOn_const.mul (hf.continuous.continuousOn.div
          ((continuous_id.sub continuous_const).pow _).continuousOn
            (fun z hz => pow_ne_zero _ (gasc_circle_one_regular hz)))).circleIntegrable (by norm_num)
      have hs := circleIntegral.integral_sub ha hbc
      simp only [Pi.sub_apply] at hs
      rw [hm] at hs
      exact hs.symm.trans hzero
    have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have hval : (∮ z in C((0:ℂ),2),b z)=(∮ z in C((0:ℂ),2),a z)/((n+1:ℕ):ℂ) := by
      apply (eq_div_iff hn).mpr
      linear_combination -hlin
    change (∮ z in C((0:ℂ),2),b z)= _
    rw [hval]
    change (∮ z in C((0:ℂ),2),deriv f z/(z-1)^(n+1))/((n+1:ℕ):ℂ)= _
    rw [ih (deriv f) hdf,←iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
    have hfact : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hn,hfact]
    <;> ring

end RWZ
