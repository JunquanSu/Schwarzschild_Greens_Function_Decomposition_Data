import RWZ.PhysicalQNMPaired

namespace RWZ.PhysicalQNMPaired.Controls
open Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

theorem actual_ell2_right_inside :
    Summable (fun n => ‖plusMode 2 (by decide) n 1 2 4‖) :=
  actual_plus_strict_inside 2 (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem actual_ell2_left_inside :
    Summable (fun j => ‖pairedTail 2 (by decide) 0 (-1) (-2) 4 j‖) :=
  actual_all_paired_strict_inside 2 (by decide) (by norm_num) (by norm_num) (by norm_num) 0

theorem actual_ell2_cross_inside :
    Summable (fun j => ‖pairedTail 2 (by decide) 0 (-1) 2 4 j‖) :=
  actual_all_paired_strict_inside 2 (by decide) (by norm_num) (by norm_num) (by norm_num) 0

theorem actual_ell2_reverse_inside :
    Summable (fun j => ‖pairedTail 2 (by decide) 0 2 (-1) 4 j‖) :=
  actual_all_paired_strict_inside 2 (by decide) (by norm_num) (by norm_num) (by norm_num) 0

theorem actual_ell2_opposite_roots :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ j : ℕ, ActualPairFacts 2 (by decide) (N+j) (-1) 2 :=
  actual_physical_tail 2 (by decide) (-1) 2

theorem clockwise_known : (-Complex.I)*(Complex.I*(1:ℂ))=1 := by simp

theorem wrong_source_sign : (-Complex.I)*(Complex.I*(1:ℂ)) ≠ -1 := by norm_num

theorem wrong_pair_sign : Complex.I+conj Complex.I ≠ Complex.I-conj Complex.I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

theorem imaginary_mode_can_cancel :
    Complex.I ≠ 0 ∧ Complex.I+conj Complex.I=0 := by simp

theorem leading_outside_can_cancel :
    (∀ n : ℕ, leadingMode n (-Real.pi/height) ≠ 0) ∧
      Summable (fun n => ‖cancellationControl n‖) :=
  ⟨nonzero_individual_leading_at_exception,cancellationControl_converges⟩

theorem negative_half_period_phase :
    Real.sin (height*(-Real.pi/(2*height))) ≠ 0 := by
  have hh : height ≠ 0 := ne_of_gt (lt_trans (by norm_num) height_clearance)
  rw [show height*(-Real.pi/(2*height))=-(Real.pi/2) by field_simp; ring,
    Real.sin_neg,Real.sin_pi_div_two]
  norm_num

theorem actual_ell2_right_outside :
    ¬ ∃ L : ℂ, Tendsto (pairedPartialSum 2 (by decide) 0 1 2 (3-Real.pi/(2*height))) atTop (𝓝 L) := by
  have hh : 0 < height := lt_trans (by norm_num) height_clearance
  have hd : 0 < Real.pi/(2*height) := by positivity
  apply actual_all_paired_strict_outside 2 (by decide) (by norm_num) (by norm_num)
  · norm_num
    linarith
  · have he : (3-Real.pi/(2*height))-(|1|+|2|)= -Real.pi/(2*height) := by norm_num; ring
    rw [he]
    exact negative_half_period_phase

end RWZ.PhysicalQNMPaired.Controls

/-
PHYSICAL_QNM_PAIRED_NOTEBOOK_BEGIN
Notebook[{Cell["Actual QNM pairing: exact phase, source and cancellation controls", "Title"], Cell["These are independent exact algebra/model controls; actual physical pole, residue and convergence theorems are established by Lean. A zero model pair is a falsification of inference from upper errors, not an actual RW counterexample.", "Text"], Cell[BoxData["ClearAll[\"Global`*\"];\nshift=1/4; sourceWeight=-I; pairSign=1;\nh=Log[3]/(4 Pi); rad[n_]:=n/2+shift; cen[n_]:=-rad[n]-I h;\nmu[s_]:=Exp[2 Pi I s]; m[n_]:=FullSimplify[mu[cen[n]]];\nkap=1/(4 Pi Exp[2 Pi h]); amp[n_]:=1/(4 Pi m[n]);\nwave[n_]:=FullSimplify[(m[n]-1/m[n])/(2 I)];\nmode[n_,d_]:=FullSimplify[Exp[-I h d] amp[n]];\npair[n_,d_]:=FullSimplify[mode[n,d]+pairSign Conjugate[mode[n,d]]];\nchecks=Flatten[{\n Table[FullSimplify[m[n]==(-I)(-1)^n Sqrt[3]],{n,0,3}],\n {FullSimplify[sourceWeight I==1],FullSimplify[I Conjugate[1+2 I]==-Conjugate[I(1+2 I)]],\n  FullSimplify[I(-1+I)==-I(1-I)], FullSimplify[(1+2 I)+Conjugate[1+2 I]==2 Re[1+2 I]]},\n Table[FullSimplify[pair[n,d]==2 kap(-1)^n Sin[h d]],{n,0,1},{d,{0,Pi/(2 h),-Pi/h,Pi/(3 h)}}],\n Table[{FullSimplify[amp[n]==1/(4 Pi m[n])],FullSimplify[wave[n]^2 amp[n]==1/(3 Pi m[n])],\n   FullSimplify[wave[n]amp[n]==-I/(6 Pi)]},{n,0,3}],\n Table[{FullSimplify[pair[n,-Pi/h]==0],FullSimplify[Abs[mode[n,-Pi/h]]==kap]},{n,0,3}],\n Table[FullSimplify[Abs[wave[n]]>=1],{n,0,3}]\n}];\nIf[Length[checks]===40&&And@@(TrueQ/@checks),Print[\"PHYSICAL_QNM_PAIRED_NOTEBOOK_PASS 40\"],Print[\"REJECT \",Length[checks],\" \",Position[checks,Except[True],{1}]];Exit[1]];"], "Input"]}]
PHYSICAL_QNM_PAIRED_NOTEBOOK_END
-/
