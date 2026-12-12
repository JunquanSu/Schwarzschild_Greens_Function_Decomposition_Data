import RWZ.PhysicalIncidenceProjectorBanks
import RWZ.HorizonCriticalOuterLegsFree

namespace RWZ.PhysicalIncidenceSmallTransport
open Set Filter Metric GreenKernel
open scoped Topology

noncomputable def normalize (s : ℂ) : RadialState →L[ℂ] RadialState :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (s⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)
noncomputable def unnormalize (s : ℂ) : RadialState →L[ℂ] RadialState :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (s • ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The SAME finite physical propagator, expressed in (u,u_X/s). -/
noncomputable def flow (V : ℝ → ℝ) (s : ℂ) (A X : ℝ) : RadialState →L[ℂ] RadialState :=
  (normalize s).comp ((physicalRadialPropagator V s A X).comp (unnormalize s))

theorem flow_apply (V : ℝ → ℝ) (s : ℂ) (A X : ℝ) (v : RadialState) :
    flow V s A X v =
      ((physicalRadialPropagator V s A X (v.1,s*v.2)).1,
        (physicalRadialPropagator V s A X (v.1,s*v.2)).2/s) := by
  simp [flow,normalize,unnormalize,div_eq_mul_inv,mul_comm]

theorem flow_initial (V : ℝ → ℝ) {s : ℂ} (hs : s ≠ 0) (A : ℝ) :
    flow V s A A = ContinuousLinearMap.id ℂ RadialState := by
  apply ContinuousLinearMap.ext
  intro v
  simp [flow_apply,physical_radial_propagator_initial,hs]

theorem flow_hasDerivAt {V : ℝ → ℝ} (hV : Continuous V) {s : ℂ} (hs : s ≠ 0)
    (A X : ℝ) (v : RadialState) :
    HasDerivAt (fun Y => flow V s A Y v)
      (s*(flow V s A X v).2,
        s*(flow V s A X v).1+((V X:ℂ)/s)*(flow V s A X v).1) X := by
  have hd := physical_radial_propagator_derivative hV s A X (v.1,s*v.2)
  have h1 : HasDerivAt (fun Y => (physicalRadialPropagator V s A Y (v.1,s*v.2)).1)
      (physicalRadialPropagator V s A X (v.1,s*v.2)).2 X := hd.fst
  have h2 : HasDerivAt (fun Y => (physicalRadialPropagator V s A Y (v.1,s*v.2)).2)
      ((s^2+(V X:ℂ))*(physicalRadialPropagator V s A X (v.1,s*v.2)).1) X := hd.snd
  have h := h1.prodMk (h2.div_const s)
  convert h using 1
  · funext Y
    exact flow_apply V s A Y v
  · rw [flow_apply]
    apply Prod.ext <;> dsimp only <;> field_simp [hs]
    ring

noncomputable def point (R t : ℝ) : ℝ := -(1/R)+(2/R)*t

theorem point_hasDerivAt (R t : ℝ) : HasDerivAt (point R) (2/R) t := by
  change HasDerivAt (fun u : ℝ => -(1/R)+(2/R)*u) (2/R) t
  simpa only [zero_add,mul_one] using
    (hasDerivAt_const t (-(1/R))).add ((hasDerivAt_id t).const_mul (2/R))

theorem flow_rescaled_hasDerivAt {V : ℝ → ℝ} (hV : Continuous V) {s : ℂ} (hs : s ≠ 0)
    (R t : ℝ) (v : RadialState) :
    HasDerivAt (fun u => flow V s (-(1/R)) (point R u) v)
      (((2/R:ℝ):ℂ)*s*(flow V s (-(1/R)) (point R t) v).2,
        (((2/R:ℝ):ℂ)*s)*(flow V s (-(1/R)) (point R t) v).1+
          (((2/R:ℝ):ℂ)*(V (point R t):ℂ)/s)*(flow V s (-(1/R)) (point R t) v).1) t := by
  have hd := (flow_hasDerivAt hV hs (-(1/R)) (point R t) v).scomp t (point_hasDerivAt R t)
  convert hd using 1
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Complex.real_smul,smul_eq_mul]
  · ring
  · ring

end RWZ.PhysicalIncidenceSmallTransport

#print axioms RWZ.PhysicalIncidenceSmallTransport.flow_hasDerivAt
