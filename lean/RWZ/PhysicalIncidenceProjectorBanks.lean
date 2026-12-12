import RWZ.PhysicalIncidenceProjectorControls

/-! Bank bookkeeping added after the initial six-module freeze. The
physical projector is unchanged. Its factor 1-mu^(-2) can be used on
either bank; the conjugate bank convention instead multiplies it by
-mu^2. Model leading shears are still unproved physical inputs. -/
namespace RWZ.PhysicalIncidenceProjector
open Set Filter Metric GreenKernel ExteriorJost
open scoped Topology

theorem multiplier_neg (s : ℂ) : horizonFloquetMultiplier (-s) = (horizonFloquetMultiplier s)⁻¹ := by
  unfold horizonFloquetMultiplier
  rw [show 2*(Real.pi:ℂ)*Complex.I*(-s) = -(2*(Real.pi:ℂ)*Complex.I*s) by ring,Complex.exp_neg]

theorem multiplier_square (s : ℂ) :
    (horizonFloquetMultiplier s)^2 = Complex.exp (4*(Real.pi:ℂ)*Complex.I*s) := by
  unfold horizonFloquetMultiplier
  rw [pow_two,←Complex.exp_add]
  congr 1
  ring

theorem opposite_factor_relation (s : ℂ) :
    -(horizonFloquetMultiplier s)^2*factor s = 1-Complex.exp (4*(Real.pi:ℂ)*Complex.I*s) := by
  rw [←factor_ratio,multiplier_neg,←multiplier_square]
  field_simp [multiplier_nonzero s]
  ring

noncomputable def bankScale (σ : ℝ) (s : ℂ) : ℂ :=
  if σ=1 then 1 else -(horizonFloquetMultiplier s)^2

noncomputable def bankFactor (σ : ℝ) (s : ℂ) : ℂ := bankScale σ s*factor s

noncomputable def bankHatA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a R σ : ℝ) (s : ℂ) : ℂ := bankScale σ s*hatA p ell hell a R σ s

theorem bankFactor_plus (s : ℂ) : bankFactor 1 s = 1-Complex.exp (-4*(Real.pi:ℂ)*Complex.I*s) := by
  simp [bankFactor,bankScale,factor]

theorem bankFactor_minus (s : ℂ) : bankFactor (-1) s = 1-Complex.exp (4*(Real.pi:ℂ)*Complex.I*s) := by
  simpa only [bankFactor,bankScale,show (-1:ℝ) ≠ 1 by norm_num,if_false] using opposite_factor_relation s

theorem plus_overlap_iff (s : ℂ) : 0 ≤ (ExteriorJost.damping s 1).re ↔ s.im ≤ 0 := by
  simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]

theorem minus_overlap_iff (s : ℂ) : 0 ≤ (ExteriorJost.damping s (-1)).re ↔ 0 ≤ s.im := by
  simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]

theorem bankScale_analytic (σ : ℝ) (s : ℂ) : AnalyticAt ℂ (bankScale σ) s := by
  change AnalyticAt ℂ (fun t : ℂ => if σ=1 then (1:ℂ) else -(horizonFloquetMultiplier t)^2) s
  by_cases hσ : σ=1
  · simpa only [hσ,if_pos] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) s)
  · have hh : AnalyticAt ℂ (fun t : ℂ => -(horizonFloquetMultiplier t)^2) s := by
      unfold horizonFloquetMultiplier
      fun_prop
    simpa only [hσ,if_false] using hh

theorem bankHatA_analytic_disk (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R σ : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (bankHatA p ell hell a R σ) (closedBall (-(R:ℂ)) a) :=
  fun s hs => (bankScale_analytic σ s).mul (hatA_analytic_disk p ell hell ha hR hσ s hs)

theorem bankHatA_ordinary_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0 < a) (hR : threshold p ell a ≤ R)
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (-(R:ℂ)) a)
    (hn : HorizonNonresonant s) (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    bankHatA p ell hell a R σ s = bankFactor σ s*PhysicalIncidence.Ainc p ell hell σ s := by
  unfold bankHatA bankFactor
  rw [hatA_ordinary_overlap p ell hell ha hR hσ hs hn hd]
  ring

theorem bankHatA_lateral_sequence (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R σ : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun j => bankFactor σ (strictApproach σ (-(R:ℂ)) j)*
        PhysicalIncidence.Ainc p ell hell σ (strictApproach σ (-(R:ℂ)) j)) atTop
      (𝓝 (bankHatA p ell hell a R σ (-(R:ℂ)))) := by
  have ht := strict_approach_tendsto σ (-(R:ℂ))
  have hmem : ∀ᶠ j in atTop, strictApproach σ (-(R:ℂ)) j ∈ closedBall (-(R:ℂ)) a :=
    (ht.eventually (isOpen_ball.mem_nhds (mem_ball_self ha))).mono
      (fun _ hs => ball_subset_closedBall hs)
  have hraw : 0 ≤ (ExteriorJost.damping (-(R:ℂ)) σ).re := by
    simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re,Complex.mul_im]
  have hd (j : ℕ) := strict_approach_mem hσ hraw j
  have hf := ((bankHatA_analytic_disk p ell hell ha hR hσ _
    (mem_closedBall_self ha.le)).continuousAt.tendsto).comp ht
  apply hf.congr'
  filter_upwards [hmem] with j hj
  exact bankHatA_ordinary_overlap p ell hell ha hR hσ hj (full_kernel_bank_nonresonant (hd j)) (hd j).le

/-- Exact sigma-minus MODEL after the analytic factor -mu^2: both
second coefficients have -2i*mu. No actual conjugacy/matching is premise. -/
theorem minus_bank_model (mu : ℂ) :
    horizonStateDet ((1-mu^2,-2*Complex.I*mu):RadialState) (-2*Complex.I*mu,1) = 1+3*mu^2 := by
  unfold horizonStateDet
  dsimp only
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem minus_bank_using_plus_factor {mu : ℂ} (hmu : mu ≠ 0) :
    horizonStateDet ((1-mu⁻¹^2,2*Complex.I/mu):RadialState) (-2*Complex.I*mu,1) = -3-mu⁻¹^2 := by
  unfold horizonStateDet
  dsimp only
  field_simp [hmu]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem wrong_bank_model_rejected : (1+3*(1/2:ℂ)^2) ≠ 1+3*(1/2:ℂ)⁻¹^2 := by norm_num

end RWZ.PhysicalIncidenceProjector

#print axioms RWZ.PhysicalIncidenceProjector.bankHatA_analytic_disk
#print axioms RWZ.PhysicalIncidenceProjector.bankHatA_ordinary_overlap
#print axioms RWZ.PhysicalIncidenceProjector.bankHatA_lateral_sequence

/-
Retained saved-input Notebook; model checks are not physical premises.
PHYSICAL_INCIDENCE_PROJECTOR_BANKS_NOTEBOOK_BEGIN
Notebook[{
Cell["Bank-aware regularization: exact sigma-plus and sigma-minus model dictionary", "Title"],
Cell["This standalone exact algebra supplements the unchanged physical projector. The sigma-plus model uses U=(2i/mu,1), factor=1-mu^(-2). The conjugate sigma-minus candidate uses U=(-2i mu,1), factor=1-mu^2. The new bankHatA theorem proves actual analytic conversion by -mu^2; no physical leading shear, conjugacy estimate or N1 bound is inferred from this Notebook. The physical P, e1 and companion V2 are unchanged by bank naming.", "Text"],
Cell[BoxData["ClearAll[m,rr,yy,ss];\nchecks=Association[];\nck[name_,p_]:=(checks[name]=TrueQ[p]);\nass=Element[m,Complexes]&&m!=0;\nhplus={1-1/m^2,2 I/m}; uplus={2 I/m,1};\nhminus=FullSimplify[-m^2 hplus,Assumptions->ass]; uminus={-2 I m,1};\nck[\"plus regularized H\",hplus==={1-1/m^2,2 I/m}];\nck[\"minus regularized H\",hminus==={1-m^2,-2 I m}];\nck[\"sigma plus model\",FullSimplify[Det[{hplus,uplus}]-(1+3/m^2),Assumptions->ass]===0];\nck[\"sigma minus model\",FullSimplify[Det[{hminus,uminus}]-(1+3 m^2),Assumptions->ass]===0];\nck[\"wrong same-factor bank model rejected\",FullSimplify[Det[{hplus,uminus}]-(-3-1/m^2),Assumptions->ass]===0];\nck[\"analytic regularizer conversion\",FullSimplify[-m^2(1-1/m^2)-(1-m^2),Assumptions->ass]===0];\nck[\"bank models differ\",(1+3 m^2/.m->1/2)!=(1+3/m^2/.m->1/2)];\nck[\"plus physical overlap sign\",FullSimplify[Re[(-rr+I yy) I],Assumptions->Element[{rr,yy},Reals]]===-yy];\nck[\"minus physical overlap sign\",FullSimplify[Re[(-rr+I yy)(-I)],Assumptions->Element[{rr,yy},Reals]]===yy];\nck[\"model conjugacy factor\",FullSimplify[Conjugate[1-1/(1/Conjugate[m])^2]-(1-m^2),Assumptions->ass]===0];\nck[\"model conjugacy H row\",FullSimplify[Conjugate[hplus/.m->1/Conjugate[m]]-hminus,Assumptions->ass]==={0,0}];\nchecks"], "Input"]
}]
PHYSICAL_INCIDENCE_PROJECTOR_BANKS_NOTEBOOK_END
-/
