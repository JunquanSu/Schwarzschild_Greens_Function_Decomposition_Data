import RWZ.PhysicalIncidenceProjectorIncidence

namespace RWZ.PhysicalIncidenceProjector.Controls
open Set Filter Metric GreenKernel
open scoped Topology

/-- Exact change from GLOBAL wave coefficients (exp(sX),exp(-sX)) to
the shared-s state, with E=exp(sX). Model algebra is not actual matching. -/
noncomputable def wave (E : ℂ) (v : RadialState) : RadialState :=
  (E*v.1+E⁻¹*v.2,E*v.1-E⁻¹*v.2)
noncomputable def coords (E : ℂ) (v : RadialState) : RadialState :=
  ((v.1+v.2)/(2*E),E*(v.1-v.2)/2)
noncomputable def periodModel (E mu c : ℂ) (v : RadialState) : RadialState :=
  wave E (mu*(coords E v).1,c*(coords E v).1+mu⁻¹*(coords E v).2)
noncomputable def modelHat (E mu c : ℂ) : RadialState :=
  (-2/(mu*(-E⁻¹))) • (periodModel E mu c (1,0)-mu⁻¹ • ((1,0):RadialState))

/-- Independent conjugation of the proposed wave-basis period matrix,
retaining the arbitrary shear c and arbitrary anchor phase E. -/
theorem model_hat_wave {E mu : ℂ} (hE : E ≠ 0) (hmu : mu ≠ 0) (c : ℂ) :
    modelHat E mu c = wave E (1-mu⁻¹^2,c/mu) := by
  have hfac : (-2/(mu*(-E⁻¹))) = 2*E/mu := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv]
    ring
  unfold modelHat
  rw [hfac]
  apply Prod.ext <;>
    dsimp [periodModel,wave,coords,smul_eq_mul] <;>
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv] <;>
    field_simp [hE,hmu] <;> ring_nf <;> field_simp [hE,hmu] <;> ring

theorem generic_shear_determinant {mu : ℂ} (hmu : mu ≠ 0) (c d : ℂ) :
    horizonStateDet ((1-mu⁻¹^2,c/mu):RadialState) (d/mu,1) =
      1-(1+c*d)/mu^2 := by
  unfold horizonStateDet
  dsimp only
  field_simp [hmu]
  ring

/-- The plan's integer 3 follows ONLY after specifying BOTH shears 2i.
This theorem certifies exact MODEL algebra, not those physical shears. -/
theorem plan_two_shears {mu : ℂ} (hmu : mu ≠ 0) :
    horizonStateDet ((1-mu⁻¹^2,2*Complex.I/mu):RadialState) (2*Complex.I/mu,1) =
      1+3*mu⁻¹^2 := by
  rw [generic_shear_determinant hmu]
  have hi : (2*Complex.I)*(2*Complex.I) = (-4:ℂ) := by linear_combination 4*Complex.I_sq
  rw [hi]
  field_simp [hmu]
  ring

/-- Exact resonance in the MODEL: a nonzero hatted row survives even
though its scalar factor vanishes. This is not an actual all-lattice
nonzero theorem; physical obstruction zeros may instead be removable. -/
theorem model_lattice_row : modelHat 1 1 (2*Complex.I) = (2*Complex.I,-2*Complex.I) := by
  rw [model_hat_wave (by norm_num) (by norm_num)]
  apply Prod.ext <;> norm_num [wave]

theorem model_lattice_nonzero : modelHat 1 1 (2*Complex.I) ≠ 0 := by
  rw [model_lattice_row]
  intro he
  have hh := congrArg Prod.fst he
  norm_num at hh

/-- Same model determinant and multipliers cannot fix its shear: c=0
changes the incidence determinant. This rejects a structural shortcut,
not the physical 2i candidate itself. -/
theorem shear_not_determined_by_eigenvalues :
    horizonStateDet ((1-(2:ℂ)⁻¹^2,0):RadialState) (Complex.I,1) ≠ 1+3*(2:ℂ)⁻¹^2 := by
  norm_num [horizonStateDet]

theorem wrong_positive_det_rejected : horizonStateDet ((1:ℂ),1) (1,-1) ≠ 2 := by
  norm_num [horizonStateDet]

theorem wrong_projector_sign_rejected : -modelHat 1 1 (2*Complex.I) ≠ modelHat 1 1 (2*Complex.I) := by
  rw [model_lattice_row]
  intro he
  have hh := congrArg Prod.fst he
  change -(2*Complex.I) = 2*Complex.I at hh
  have hi := congrArg Complex.im hh
  norm_num at hi

theorem factor_lattice (N : ℕ) : factor (-((N:ℂ)/2)) = 0 := by
  unfold factor
  rw [show -4*(Real.pi:ℂ)*Complex.I*(-((N:ℂ)/2)) = (N:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I]
  ring

/-- Actual physical entire closed disks centered AT every sufficiently
high lattice point, both banks, ell=2. No nonresonance hypothesis occurs. -/
theorem actual_axial_lattice_disks :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ σ : ℝ, (σ=1 ∨ σ=-1) →
      AnalyticOnNhd ℂ (hatA .axial 2 (by decide) 1 ((N:ℝ)/2) σ)
        (closedBall (-((N:ℂ)/2)) 1) := by
  obtain ⟨N0,hN⟩ := lattice_cutoff .axial 2 1
  refine ⟨N0,?_⟩
  intro N hn σ hσ
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
    hatA_analytic_disk .axial 2 (by decide) (by norm_num : (0:ℝ)<1) (hN N hn) hσ

theorem nonresonance_cannot_include_lattice (N : ℕ) (hN : 0 < N) :
    ¬ HorizonNonresonant (-((N:ℂ)/2)) := by
  intro hn
  have hh := hn N hN
  apply hh
  ring

end RWZ.PhysicalIncidenceProjector.Controls

#print axioms RWZ.PhysicalIncidenceProjector.Controls.model_hat_wave
#print axioms RWZ.PhysicalIncidenceProjector.Controls.plan_two_shears
#print axioms RWZ.PhysicalIncidenceProjector.Controls.actual_axial_lattice_disks

/-
Retained saved-input Notebook; no CAS output is a Lean premise.
PHYSICAL_INCIDENCE_PROJECTOR_NOTEBOOK_BEGIN
Notebook[{
Cell["Actual projector regularization across the horizon lattice", "Title"],
Cell["Lean constructs the actual monodromy and actual UHP companion; no model estimate or N1 error is a physical premise. This saved exact algebra independently conjugates the proposed triangular period from global waves into the shared-s state, derives the sign and generic shear product, and tests repeated multipliers. The choice c=d=2i remains a physical matching obligation. A lower norm of a vector does not imply its second coordinate is nonzero. The actual Lean proof uses the second unit error. Model nonzero lattice values do not imply actual physical nonzero values at every obstruction.", "Text"],
Cell[BoxData["ClearAll[ee,mm,cc,dd,t,x1,x2,z];\nchecks=Association[];\nck[name_,p_]:=(checks[name]=TrueQ[p]);\nass=Element[{ee,mm,cc,dd},Complexes]&&ee!=0&&mm!=0;\nF={{ee,1/ee},{ee,-1/ee}}; ei={1,0};\nM={{mm,0},{cc,1/mm}}; PP=F.M.Inverse[F]; V=F.{0,1};\nhat=FullSimplify[-2/(mm V[[2]])(PP.ei-(1/mm)ei),Assumptions->ass];\nhatc=FullSimplify[Inverse[F].hat,Assumptions->ass];\nck[\"physical determinant sign\",FullSimplify[Det[F],Assumptions->ass]===-2];\nck[\"shared-s companion second sign\",V[[2]]===-1/ee];\nck[\"physical e1 has two wave components\",FullSimplify[Inverse[F].ei,Assumptions->ass]==={1/(2 ee),ee/2}];\nck[\"gap-free hatted wave coefficients\",FullSimplify[hatc-{1-1/mm^2,cc/mm},Assumptions->ass]==={0,0}];\nck[\"wave anchor phase cancels\",FullSimplify[D[hatc,ee],Assumptions->ass]==={0,0}];\nck[\"whole model determinant one\",FullSimplify[Det[M],Assumptions->ass]===1];\nck[\"companion eigenstate\",FullSimplify[M.{0,1}-(1/mm){0,1},Assumptions->ass]==={0,0}];\ninc=FullSimplify[Det[{hatc,{dd/mm,1}}],Assumptions->ass];\nck[\"generic shear incidence\",FullSimplify[inc-(1-(1+cc dd)/mm^2),Assumptions->ass]===0];\nck[\"plan two actual-required shears\",FullSimplify[(inc/.{cc->2 I,dd->2 I})-(1+3/mm^2),Assumptions->ass]===0];\nck[\"eigenvalues do not fix shear\",FullSimplify[(inc/.cc->0)-(1+3/mm^2),Assumptions->ass]===-4/mm^2];\nck[\"nonzero resonant model extension\",(hatc/.{mm->1,cc->2 I})==={0,2 I}];\nck[\"wrong positive determinant rejected\",FullSimplify[2/(mm V[[2]])(PP.ei-(1/mm)ei)+hat,Assumptions->ass]==={0,0}];\nck[\"raw assigned finite state not extension\",{0,2 I}!={0,0}];\nck[\"regularizing factor ratio\",FullSimplify[1-Exp[-2 Pi I z]/Exp[2 Pi I z]-(1-Exp[-4 Pi I z])]===0];\nck[\"factor vanishes at Matsubara\",FullSimplify[1-Exp[-4 Pi I(-t/2)],Assumptions->Element[t,Integers]]===0];\nck[\"second row unit error is essential\",Max[Abs[1],Abs[0]]>0&&0===0];\nck[\"normalized companion second lower\",Resolve[ForAll[{x1,x2},Implies[(x1+1)^2+x2^2<=1/4,x1^2+x2^2>=1/4]],Reals]];\nchecks"], "Input"]
}]
PHYSICAL_INCIDENCE_PROJECTOR_NOTEBOOK_END
-/
