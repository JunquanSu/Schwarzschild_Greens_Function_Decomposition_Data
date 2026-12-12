import RWZ.SpectralContourPolePhysical

namespace RWZ.SpectralContourRemoval
open Set Filter Metric Complex Finset
open scoped Topology BigOperators

/-- The order and regular remainder are constructed from meromorphy;
all coefficients remain the actual derivatives of the cleared numerator. -/
structure Expansion (f : ℂ→ℂ) (a : ℂ) where
  order : ℕ
  regular : ℂ→ℂ
  numerator_analytic : AnalyticAt ℂ (fun z=>(z-a)^(order+1)*f z) a
  regular_analytic : AnalyticAt ℂ regular a
  identity : ∀ z : ℂ,z≠a → f z=
    (∑ j∈range (order+1),
      (iteratedDeriv j (fun w=>(w-a)^(order+1)*f w) a/(j.factorial:ℂ))/(z-a)^(order+1-j))+regular z

noncomputable def fromMeromorphic {f : ℂ→ℂ} {a : ℂ} (hf : MeromorphicAt f a) : Expansion f a := by
  let e := SpectralContourPole.meromorphic_principal_part hf
  let m := e.choose
  let h := e.choose_spec.choose
  have hs := e.choose_spec.choose_spec
  exact ⟨m,h,hs.1,hs.2.1,hs.2.2⟩

noncomputable def Expansion.principal {f : ℂ→ℂ} {a : ℂ} (e : Expansion f a) (z : ℂ) : ℂ :=
  ∑ j∈range (e.order+1),
    (iteratedDeriv j (fun w=>(w-a)^(e.order+1)*f w) a/(j.factorial:ℂ))/(z-a)^(e.order+1-j)

theorem Expansion.principal_analytic_away {f : ℂ→ℂ} {a z : ℂ} (e : Expansion f a) (hz : z≠a) :
    AnalyticAt ℂ e.principal z := by
  apply Finset.analyticAt_sum
  intro j _
  exact analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _)
    (pow_ne_zero _ (sub_ne_zero.mpr hz))

theorem Expansion.identity_off {f : ℂ→ℂ} {a z : ℂ} (e : Expansion f a) (hz : z≠a) :
    f z=e.principal z+e.regular z := e.identity z hz

end RWZ.SpectralContourRemoval
