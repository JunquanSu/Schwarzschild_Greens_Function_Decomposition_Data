import RWZ.SpectralContourCompletionLeftCircle
import RWZ.SpectralContourCompletionLeftUpperOld
import RWZ.HorizonArcDirect
import RWZ.HorizonArcReflected

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval

theorem corner_arc_lower_frequency (m : ℕ) (θ : ℝ) :
    cornerArc 1 (-1) (goodRadius m) θ=horizonArcLowerK m θ := by
  apply Complex.ext <;>
    simp [cornerArc,horizonArcLowerK,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem corner_arc_upper_frequency (R θ : ℝ) (hθ : θ∈Icc 0 Real.pi) :
    cornerArc 1 1 R θ=clippedCircle R θ := by
  unfold clippedCircle upperCircle
  rw [clipped_angle_eq θ hθ]
  apply Complex.ext <;>
    simp [cornerArc,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem corner_arc_tangent (η R θ : ℝ) (hη : η=1 ∨ η= -1) :
    cornerArcDerivative 1 η R θ=(η:ℂ)*I*cornerArc 1 η R θ := by
  rcases hη with rfl|rfl <;> unfold cornerArcDerivative cornerArc <;> push_cast <;> ring_nf <;> simp [Complex.I_sq]

theorem actual_left_lower_circle_density (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) (θ : ℝ) :
    semicircleDensity (leftDirectIntegrand p ell hell T X Y) (-1) (goodRadius m) θ=
      horizonArcDirectDensity p ell hell m T X Y θ := by
  unfold semicircleDensity
  rw [corner_arc_tangent (-1) _ _ (Or.inr rfl),corner_arc_lower_frequency]
  unfold leftDirectIntegrand horizonArcDirectDensity horizonArcLowerS
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,smul_eq_mul]
  ring

theorem actual_left_upper_circle_density (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ)
    (hQ : potentialMass (physicalPotential p ell)<goodRadius m)
    {θ : ℝ} (hθ : θ∈Ioo 0 Real.pi) :
    semicircleDensity (leftReflectedGerm p ell hell T X Y) 1 (goodRadius m) θ=
      horizonLeftReflectedDensity (horizonArcExpansion p ell hell) m T X Y θ := by
  let d := horizonArcExpansion p ell hell
  let k := clippedCircle (goodRadius m) θ
  let s := horizonLeftCircle m θ
  have hθc : θ∈Icc 0 Real.pi := ⟨hθ.1.le,hθ.2.le⟩
  have hsdef : s= -I*k := rfl
  have hnorm : ‖k‖=goodRadius m := by
    have he := horizon_left_circle_norm m θ
    simpa only [horizonLeftCircle,goodRadius,norm_mul,norm_neg,norm_I,one_mul] using he
  have hi : 0<k.im := by
    have hh : 0<(-I*k).re := by
      simpa only [s,horizonLeftCircle,goodRadius] using horizon_left_circle_positive m θ hθ
    simpa [Complex.mul_re,Complex.mul_im] using hh
  have hVi : Integrable d.V := by rw [horizon_arc_physical_potential];exact (physical_potential_properties p ell hell).2.1
  have hsd : s∈complexHorizonDomain d.V :=
    ⟨horizon_left_circle_positive m θ hθ,by
      rw [horizon_arc_physical_potential,horizon_left_circle_norm];exact hQ⟩
  have hS := horizon_upper_reflected_eq_full_sub_direct d hVi hsd
    (horizon_left_circle_nonresonant m θ).2 X Y
  have hIs : I*s=k := by rw [hsdef];simp [←mul_assoc]
  rw [hIs] at hS
  have hOld := actual_upper_old_kernel p ell hell T X Y hi (by rw [hnorm];exact hQ)
  have hproof : upperUnitJostGreen (physical_potential_properties p ell hell).2.1
      (physical_potential_properties p ell hell).1 k X Y=upperUnitJostGreen hVi d.continuous k X Y := by
    cases p <;> rfl
  rw [hproof] at hOld
  have hG : leftReflectedGerm p ell hell T X Y k=
      Complex.exp (s*(T:ℂ))*horizonUpperReflectedSplit d s X Y := by
    unfold leftReflectedGerm leftDirectIntegrand
    rw [hOld,hS,hsdef]
    dsimp only [d]
    ring
  unfold semicircleDensity
  rw [corner_arc_tangent 1 _ _ (Or.inl rfl),corner_arc_upper_frequency _ _ hθc]
  change ((1:ℂ)*I*k)•leftReflectedGerm p ell hell T X Y k=_
  rw [hG]
  unfold horizonLeftReflectedDensity
  change ((1:ℂ)*I*k)•(Complex.exp (s*(T:ℂ))*horizonUpperReflectedSplit d s X Y)=
    Complex.exp (s*(T:ℂ))*horizonUpperReflectedSplit d s X Y*(-s)
  rw [hsdef]
  simp only [smul_eq_mul]
  ring

end RWZ.SpectralContourCompletion
