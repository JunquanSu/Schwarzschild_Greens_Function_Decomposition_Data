import RWZ.HorizonObstructionLeaverFunctions
import RWZ.HorizonObstructionLeaverResonance

namespace RWZ.HorizonObstructionLeaver
open Complex Filter
open scoped Topology

noncomputable def horizonCoordinate (u : ℂ) : ℂ := -u*Complex.exp (1+u)

@[simp] theorem horizonCoordinate_zero : horizonCoordinate 0=0 := by simp [horizonCoordinate]

theorem horizonCoordinate_analytic (u : ℂ) : AnalyticAt ℂ horizonCoordinate u := by
  unfold horizonCoordinate
  exact analyticAt_id.neg.mul ((analyticAt_const.add analyticAt_id).cexp)

theorem horizonCoordinate_hasDeriv (u : ℂ) :
    HasDerivAt horizonCoordinate (-Complex.exp (1+u)*(1+u)) u := by
  have hd := (hasDerivAt_id u).neg.mul
    ((Complex.hasDerivAt_exp (1+u)).comp u ((hasDerivAt_const u (1:ℂ)).add (hasDerivAt_id u)))
  apply hd.congr_deriv
  simp only [Function.comp_apply,id_eq]
  ring

theorem horizonCoordinate_first_hasDeriv (u : ℂ) :
    HasDerivAt (fun z => -Complex.exp (1+z)*(1+z)) (-Complex.exp (1+u)*(u+2)) u := by
  have he := (Complex.hasDerivAt_exp (1+u)).comp u
    ((hasDerivAt_const u (1:ℂ)).add (hasDerivAt_id u))
  apply (he.neg.mul ((hasDerivAt_const u (1:ℂ)).add (hasDerivAt_id u))).congr_deriv
  simp only [Function.comp_apply,id_eq]
  ring

theorem actual_Lambert_coordinate {u : ℂ} (hu : ‖u‖≤1)
    (hq : ‖horizonCoordinate u‖<1) : physicalComplexRho (horizonCoordinate u)=1+u := by
  have hfix : -u=horizonCoordinate u*Complex.exp (-u-1) := by
    unfold horizonCoordinate
    rw [mul_assoc,←Complex.exp_add]
    rw [show 1+u+(-u-1)=(0:ℂ) by ring,Complex.exp_zero,mul_one]
  have h := physical_lambert_unique (horizonCoordinate u) (-u) hq (by simpa using hu) hfix
  simp only [physicalComplexRho,←h]
  ring

theorem actual_RW_coordinate {u : ℂ} (hu : ‖u‖≤1)
    (hq : ‖horizonCoordinate u‖<1) (L : ℝ) :
    physicalComplexRW L (horizonCoordinate u)=complexRWPotential L (1+u) := by
  simp only [physicalComplexRW,actual_Lambert_coordinate hu hq]

theorem actual_RW_coordinate_eventually (L : ℝ) :
    ∀ᶠ u in 𝓝 (0:ℂ),physicalComplexRW L (horizonCoordinate u)=complexRWPotential L (1+u) := by
  have h1 : ∀ᶠ u in 𝓝 (0:ℂ),‖u‖<1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
  have h2 : ∀ᶠ u in 𝓝 (0:ℂ),‖horizonCoordinate u‖<1 := by
    have ht : Tendsto horizonCoordinate (𝓝 (0:ℂ)) (𝓝 0) := by
      simpa using (horizonCoordinate_analytic 0).continuousAt.tendsto
    exact ht.eventually h1
  filter_upwards [h1,h2] with u hu hq
  exact actual_RW_coordinate hu.le hq L

end RWZ.HorizonObstructionLeaver
