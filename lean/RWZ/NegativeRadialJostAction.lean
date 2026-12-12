import RWZ.NegativeRadialJostKernel
import RWZ.ExteriorInverseIntegral
import RWZ.ExteriorCollarIntegral
import RWZ.ComplexHorizonAnalytic
import Mathlib.MeasureTheory.Group.Integral

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter Metric Complex
open scoped Topology

def domain (A : ℝ) : Set ℂ := {r | r.re< -A}

theorem domain_open (A : ℝ) : IsOpen (domain A) :=
  isOpen_lt Complex.continuous_re continuous_const

noncomputable def majorant (A t : ℝ) : ℝ :=
  (Ioi 0).indicator (fun t=>1/(A+t)^2) t

theorem majorant_nonneg (A t : ℝ) : 0≤majorant A t := by
  unfold majorant
  by_cases ht : t∈Ioi (0:ℝ) <;> simp [ht]; positivity

theorem majorant_integral {A : ℝ} (hA : 0<A) :
    Integrable (majorant A) ∧ (∫ t,majorant A t)=1/A := by
  let g : ℝ→ℝ := (Ioi A).indicator (fun u=>1/u^2)
  have hg : Integrable g :=
    (exterior_inverse_square_integrable hA 1).1.integrable_indicator measurableSet_Ioi
  have heq : (fun t=>g (A+t))=majorant A := by
    funext t
    by_cases ht : 0<t
    · have hu : A<A+t := by linarith
      simp [g,majorant,mem_Ioi,ht,hu]
    · have hu : ¬A<A+t := by linarith
      simp [g,majorant,mem_Ioi,ht,hu]
  refine ⟨by simpa only [heq] using hg.comp_add_left A,?_⟩
  rw [←heq,integral_add_left_eq_self,integral_indicator measurableSet_Ioi]
  exact (exterior_inverse_square_integrable hA 1).2

noncomputable def action (L : ℝ) (N : ℕ) (f : ℂ→ℂ) (r : ℂ) : ℂ :=
  ∫ t in Ioi 0,kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ))

theorem density_continuous {A : ℝ} (L : ℝ) (N : ℕ) {f : ℂ→ℂ}
    (hA : 0≤A) (hf : ContinuousOn f (domain A)) {r : ℂ} (hr : r∈domain A) :
    ContinuousOn (fun t : ℝ=>kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ)))
      (Ioi 0) := by
  have hs : ContinuousOn (fun t : ℝ=>r-(t:ℂ)) (Ioi 0) := by fun_prop
  have hmap : MapsTo (fun t : ℝ=>r-(t:ℂ)) (Ioi 0) (domain A) := by
    intro t ht
    exact shifted_left hr (le_of_lt ht)
  have hb : ContinuousOn (fun t : ℝ=>measureCoefficient L (r-(t:ℂ))) (Ioi 0) := by
    have hmc : ContinuousOn (measureCoefficient L) (domain A) := by
      intro z hz
      exact (measure_analytic L (far_radial_nonzero hA hz)).continuousAt.continuousWithinAt
    exact hmc.comp hs hmap
  exact ((kernel_continuous N r).continuousOn.mul hb).mul (hf.comp hs hmap)

theorem density_bound {L A M : ℝ} {N : ℕ} {f : ℂ→ℂ}
    (hL : 0≤L) (hA : 1≤A) (hN : 0<N)
    (hf : ∀r∈domain A,‖f r‖≤M) {r : ℂ} (hr : r∈domain A)
    {t : ℝ} (ht : 0<t) :
    ‖kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ))‖
      ≤ ((2/(N:ℝ))*(L+3)*M)/(A+t)^2 := by
  have hr0 : r.re<0 := by have : r.re< -A := hr;linarith
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ((2/(N:ℝ))*((L+3)/(A+t)^2))*M := mul_le_mul
      (mul_le_mul (kernel_bound hN hr0 ht.le) (measure_shift_bound hL hA hr ht.le)
        (norm_nonneg _) (by positivity))
      (hf _ (shifted_left hr ht.le)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem action_integrable_norm_bound {L A M : ℝ} {N : ℕ} {f : ℂ→ℂ}
    (hL : 0≤L) (hA : 1≤A) (hN : 0<N)
    (hc : ContinuousOn f (domain A)) (hf : ∀r∈domain A,‖f r‖≤M)
    {r : ℂ} (hr : r∈domain A) :
    IntegrableOn (fun t : ℝ=>kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ))) (Ioi 0) ∧
    (∫t in Ioi 0,‖kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ))‖)
      ≤(2*(L+3)/((N:ℝ)*A))*M := by
  have hA0 : 0<A := by linarith
  let D : ℝ := (2/(N:ℝ))*(L+3)*M
  have hi := (majorant_integral hA0).1.const_mul D
  have hmeas := (density_continuous L N (by linarith) hc hr).aestronglyMeasurable (μ:=volume) measurableSet_Ioi
  have hm : AEStronglyMeasurable ((Ioi (0:ℝ)).indicator
      (fun t=>kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ)))) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hmeas
  have hb (t : ℝ) : ‖(Ioi (0:ℝ)).indicator
      (fun t=>kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ))) t‖≤D*majorant A t := by
    by_cases ht : t∈Ioi (0:ℝ)
    · simp only [indicator_of_mem ht,majorant]
      simpa only [D,div_eq_mul_inv,mul_assoc,one_mul] using density_bound hL hA hN hf hr ht
    · simp [ht,majorant]
  have hif := hi.mono' hm (Eventually.of_forall hb)
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hif,?_⟩
  rw [←integral_indicator measurableSet_Ioi]
  have hn := integral_mono hif.norm hi hb
  simp only [norm_indicator_eq_indicator_norm] at hn
  apply hn.trans_eq
  rw [integral_const_mul,(majorant_integral hA0).2]
  dsimp [D]
  ring

theorem action_integrable_bound {L A M : ℝ} {N : ℕ} {f : ℂ→ℂ}
    (hL : 0≤L) (hA : 1≤A) (hN : 0<N)
    (hc : ContinuousOn f (domain A)) (hf : ∀r∈domain A,‖f r‖≤M)
    {r : ℂ} (hr : r∈domain A) :
    IntegrableOn (fun t : ℝ=>kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ))) (Ioi 0) ∧
    ‖action L N f r‖≤(2*(L+3)/((N:ℝ)*A))*M := by
  have h := action_integrable_norm_bound hL hA hN hc hf hr
  exact ⟨h.1,(norm_integral_le_integral_norm _).trans h.2⟩

end RWZ.NegativeRadialJost
