import RWZ.HorizonSplitResidueParameter
import RWZ.GreenKernel

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def horizonDirectSplit (d : PhysicalHorizonExpansion) (s : ℂ) (X Y : ℝ) : ℂ :=
  canonicalHorizon d s (min X Y)*canonicalHorizon d (-s) (max X Y)/(-2*s)

noncomputable def horizonDirectSplitK (d : PhysicalHorizonExpansion) (k : ℂ) (X Y : ℝ) : ℂ :=
  horizonDirectSplit d (-Complex.I*k) X Y

noncomputable def horizonDirectResidue (d : PhysicalHorizonExpansion) (N : ℕ) (X Y : ℝ) : ℂ :=
  physicalSourceResidue d.w N/(N:ℂ)*canonicalHorizon d ((N:ℂ)/2) X*canonicalHorizon d ((N:ℂ)/2) Y

theorem horizon_direct_is_ordered_kernel (d : PhysicalHorizonExpansion) (s : ℂ) (X Y : ℝ) :
    horizonDirectSplit d s X Y = GreenKernel.kernel (canonicalHorizon d s) (canonicalHorizon d (-s)) (-2*s) X Y := rfl

theorem horizon_same_mode_ordering (f : ℝ → ℂ) (X Y : ℝ) : f (min X Y)*f (max X Y) = f X*f Y := by
  rcases le_total X Y with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm]

theorem horizon_direct_pia_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonDirectSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (horizonDirectResidue d N X Y)) := by
  have hp : 0 < (((N:ℂ)/2).re) := by simp; exact_mod_cast hN
  have hreg := (horizon_canonical_positive_analytic d (min X Y) _ hp).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {((N:ℂ)/2)}ᶜ))
  have hres := horizon_reflected_parameter_residue d N hN (max X Y)
  have hden : Tendsto (fun s : ℂ => -2*s) (𝓝[≠] ((N:ℂ)/2)) (𝓝 (-2*((N:ℂ)/2))) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : -2*((N:ℂ)/2) ≠ 0 := by simpa using neg_ne_zero.mpr hn
  have ht := (hreg.mul hres).div hden hd
  simp only [Pi.div_apply,Pi.mul_apply] at ht
  convert ht using 1
  · funext s
    unfold horizonDirectSplit
    change (s-(N:ℂ)/2)*(canonicalHorizon d s (min X Y)*canonicalHorizon d (-s) (max X Y)/(-2*s)) =
      canonicalHorizon d s (min X Y)*((s-(N:ℂ)/2)*canonicalHorizon d (-s) (max X Y))/(-2*s)
    ring
  · congr 1
    unfold horizonDirectResidue
    rcases le_total X Y with h|h
    · rw [min_eq_left h,max_eq_right h]
      field_simp [hn] <;> ring
    · rw [min_eq_right h,max_eq_left h]
      field_simp [hn] <;> ring

theorem horizon_direct_nia_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*horizonDirectSplit d s X Y)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (horizonDirectResidue d N X Y)) := by
  have hp : 0 < (((N:ℂ)/2).re) := by simp; exact_mod_cast hN
  have hreg : Tendsto (fun s : ℂ => canonicalHorizon d (-s) (max X Y))
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (canonicalHorizon d ((N:ℂ)/2) (max X Y))) := by
    have hc := (horizon_canonical_positive_analytic d (max X Y) _ hp).continuousAt
    have hn := ((continuous_neg.tendsto (-(N:ℂ)/2)).mono_left (nhdsWithin_le_nhds (s := {-(N:ℂ)/2}ᶜ)))
    simp only [neg_div,neg_neg] at hn
    simpa only [neg_div] using hc.tendsto.comp hn
  have hres := canonical_horizon_residue d N hN (min X Y)
  have hden : Tendsto (fun s : ℂ => -2*s) (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (-2*(-(N:ℂ)/2))) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : -2*(-(N:ℂ)/2) ≠ 0 := by simpa using hn
  have ht := (hres.mul hreg).div hden hd
  simp only [Pi.div_apply,Pi.mul_apply] at ht
  convert ht using 1
  · funext s
    unfold horizonDirectSplit
    change (s+(N:ℂ)/2)*(canonicalHorizon d s (min X Y)*canonicalHorizon d (-s) (max X Y)/(-2*s)) =
      ((s+(N:ℂ)/2)*canonicalHorizon d s (min X Y))*canonicalHorizon d (-s) (max X Y)/(-2*s)
    ring
  · congr 1
    unfold horizonDirectResidue
    rcases le_total X Y with h|h
    · rw [min_eq_left h,max_eq_right h]
      field_simp [hn] <;> ring
    · rw [min_eq_right h,max_eq_left h]
      field_simp [hn] <;> ring

theorem horizon_direct_pia_k_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonDirectSplitK d k X Y)
      (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 (Complex.I*horizonDirectResidue d N X Y)) :=
  horizon_residue_s_to_k (fun s => horizonDirectSplit d s X Y) _ _ (horizon_direct_pia_residue d N hN X Y)

theorem horizon_direct_nia_k_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*(-(N:ℂ)/2))*horizonDirectSplitK d k X Y)
      (𝓝[≠] (Complex.I*(-(N:ℂ)/2))) (𝓝 (Complex.I*horizonDirectResidue d N X Y)) := by
  have h := horizon_direct_nia_residue d N hN X Y
  have h' : Tendsto (fun s : ℂ => (s-(-(N:ℂ)/2))*horizonDirectSplit d s X Y)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (horizonDirectResidue d N X Y)) := by simpa only [neg_div,sub_neg_eq_add] using h
  exact horizon_residue_s_to_k (fun s => horizonDirectSplit d s X Y) _ _ h'

end RWZ
