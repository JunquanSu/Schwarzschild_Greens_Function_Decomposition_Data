import RWZ.HorizonMonodromyProjector

/-! Finite algebra only. Actual horizon/UP/eigenstate inputs are supplied
by the separate physical consumer; no high-frequency estimate is asserted. -/
namespace RWZ.QNMFloquetResidue
open Complex Set Filter
open scoped Topology

noncomputable def kappa (P : RadialState →L[ℂ] RadialState) (u : RadialState) : ℂ :=
  horizonStateDet u (P u)/2

theorem kappa_eigen_combination (P : RadialState →L[ℂ] RadialState)
    (H V : RadialState) (mu nu a b : ℂ)
    (hdet : horizonStateDet H V= -2)
    (hH : P H=mu • H) (hV : P V=nu • V) :
    kappa P (a • H+b • V)=(mu-nu)*a*b := by
  rw [kappa,P.map_add,P.map_smul,P.map_smul,hH,hV]
  simp only [horizonStateDet,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul] at hdet ⊢
  linear_combination (a*b*(nu-mu)/2)*hdet

theorem signed_cramer (H V u : RadialState) (hdet : horizonStateDet H V= -2) :
    u=(horizonStateDet V u/2) • H+(-horizonStateDet H u/2) • V := by
  have hd : horizonStateDet H V≠0 := by rw [hdet];norm_num
  have he := horizon_state_cramer H V u hd
  rw [hdet] at he
  convert he using 1
  congr 1 <;> simp only [horizonStateDet] <;> ring

/-- The exact monodromy entry factors through the ordinary incidence
coefficient. This identity never divides by an eigenvalue gap. -/
theorem kappa_factorization (P : RadialState →L[ℂ] RadialState)
    (H V u : RadialState) (mu nu : ℂ)
    (hdet : horizonStateDet H V= -2)
    (hH : P H=mu • H) (hV : P V=nu • V) :
    kappa P u=(mu-nu)*(horizonStateDet V u/2)*(-horizonStateDet H u/2) := by
  calc
    _=kappa P ((horizonStateDet V u/2) • H+(-horizonStateDet H u/2) • V) :=
      congrArg (kappa P) (signed_cramer H V u hdet)
    _=_ := kappa_eigen_combination P H V mu nu _ _ hdet hH hV

theorem zero_factor_hasDerivAt {gap a b : ℂ→ℂ} {z dg da db : ℂ}
    (hg : HasDerivAt gap dg z) (ha : HasDerivAt a da z)
    (hb : HasDerivAt b db z) (hz : b z=0) :
    HasDerivAt (fun s => gap s*a s*b s) (gap z*a z*db) z := by
  convert (hg.mul ha).mul hb using 1
  rw [hz]
  ring

theorem zero_factor_derivative {kap gap a b : ℂ→ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ gap z) (ha : DifferentiableAt ℂ a z)
    (hb : DifferentiableAt ℂ b z) (hz : b z=0)
    (he : kap=ᶠ[𝓝 z] fun s => gap s*a s*b s) :
    deriv kap z=gap z*a z*deriv b z := by
  exact ((zero_factor_hasDerivAt hg.hasDerivAt ha.hasDerivAt hb.hasDerivAt hz).congr_of_eventuallyEq he).deriv

theorem derivative_product_nonzero {g a b : ℂ} (hg : g≠0) (ha : a≠0) (hb : b≠0) :
    g*a*b≠0 := mul_ne_zero (mul_ne_zero hg ha) hb

/-- Source+1 scalar residue. The excitation coefficient has the opposite
sign, so this formula retains the explicit minus sign. -/
theorem source_residue_scalar {s g a b : ℂ}
    (hs : s≠0) (hg : g≠0) (ha : a≠0) (hb : b≠0) :
    (1/a)/(-2*s*b)= -g/(2*s*(g*a*b)) := by
  field_simp [hs,hg,ha,hb]; ring

end RWZ.QNMFloquetResidue
