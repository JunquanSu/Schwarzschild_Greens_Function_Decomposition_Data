import RWZ.HorizonSplitResidueUpper
import RWZ.HorizonSplitResidueControls
import RWZ.ComplexHorizonControls

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem horizon_upper_free_up_is_outgoing (s : ℂ) :
    horizonUpperUP horizonSplitFreeExpansion.V s = canonicalHorizon horizonSplitFreeExpansion (-s) := by
  funext X
  rw [horizon_split_free_horizon]
  change complexHorizonIN (fun _ => 0) s (-X) = Complex.exp ((-s)*(X:ℂ))
  rw [complex_horizon_zero_jost]
  congr 1
  push_cast
  ring

/-- Free UP equals the outgoing column, so its actual B coefficient and
physical reflected split vanish, without invoking difference cancellation. -/
theorem horizon_upper_free_reflection_zero (s : ℂ) (X Y : ℝ) :
    horizonUpperReflectedSplit horizonSplitFreeExpansion s X Y = 0 := by
  have hB : horizonUpConnectionB horizonSplitFreeExpansion s (horizonUpperUP horizonSplitFreeExpansion.V s) = 0 := by
    rw [horizon_upper_free_up_is_outgoing]
    unfold horizonUpConnectionB
    ring_nf
  unfold horizonUpperReflectedSplit horizonConnectedReflectedSplit
  rw [hB]
  simp

theorem horizon_upper_free_wronskian (s : ℂ) :
    horizonUpperWronskian (fun _ => 0) s = -2*s := by
  have he (t : ℂ) : complexHorizonIN (fun _ => 0) t = fun X : ℝ => Complex.exp (t*(X:ℂ)) :=
    funext (fun X => complex_horizon_zero_jost t X)
  have hd (t : ℂ) : deriv (fun X : ℝ => Complex.exp (t*(X:ℂ))) 0 = t := by
    simpa using (complex_horizon_exp_derivative t 0).deriv
  have hr : GreenKernel.reflectedPotential (fun _ => 0) = (fun _ => 0) := rfl
  simp [horizonUpperWronskian,horizonUpperUP,horizonUpperUPprime,hr,he,hd]
  ring

theorem horizon_upper_free_wrong_W_sign_rejected :
    horizonUpperWronskian (fun _ => 0) (3/2) ≠ (3:ℂ) := by
  rw [horizon_upper_free_wronskian]
  norm_num

theorem horizon_upper_free_wrong_W_factor_rejected :
    horizonUpperWronskian (fun _ => 0) (3/2) ≠ (-3/2:ℂ) := by
  rw [horizon_upper_free_wronskian]
  norm_num

theorem horizon_upper_free_quotient_origin (s : ℂ) :
    horizonUpperQuotient (fun _ => 0) s 0 0 = 1/(-2*s) := by
  have hr : GreenKernel.reflectedPotential (fun _ => 0) = (fun _ => 0) := rfl
  simp [horizonUpperQuotient,horizon_upper_free_wronskian,horizonUpperUP,hr,complex_horizon_zero_jost]

theorem horizon_upper_free_full_origin {s : ℂ} (hs : 0 < s.re) :
    upperUnitJostGreen (V := fun _ => 0) (by simp) continuous_const (Complex.I*s) 0 0 = 1/(-2*s) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hD : s ∈ complexHorizonDomain (fun _ => 0) :=
    ⟨hs,by simpa [potentialMass] using norm_pos_iff.mpr hs0⟩
  rw [horizon_upper_unit_jost_eq_quotient (by simp) continuous_const hD]
  exact horizon_upper_free_quotient_origin s

theorem horizon_upper_free_full_sign_control :
    upperUnitJostGreen (V := fun _ => 0) (by simp) continuous_const (Complex.I*(3/2)) 0 0 = (-1/3:ℂ) := by
  rw [horizon_upper_free_full_origin (by norm_num)]
  norm_num

theorem horizon_upper_free_full_wrong_sign_rejected :
    upperUnitJostGreen (V := fun _ => 0) (by simp) continuous_const (Complex.I*(3/2)) 0 0 ≠ (1/3:ℂ) := by
  rw [horizon_upper_free_full_sign_control]
  norm_num

theorem horizon_upper_free_full_wrong_factor_rejected :
    upperUnitJostGreen (V := fun _ => 0) (by simp) continuous_const (Complex.I*(3/2)) 0 0 ≠ (-2/3:ℂ) := by
  rw [horizon_upper_free_full_sign_control]
  norm_num

theorem horizon_upper_wrong_reflected_sign_rejected (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2)
    (X Y : ℝ) (hR : horizonDirectResidue d N X Y ≠ 0) :
    ¬Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonUpperReflectedSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (horizonDirectResidue d N X Y)) := by
  intro hh
  have he := tendsto_nhds_unique (horizon_upper_pia_reflected_residue d hVi N hN hQ X Y) hh
  apply hR
  linear_combination -(1/2:ℂ)*he

theorem horizon_upper_wrong_reflected_factor_rejected (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2)
    (X Y : ℝ) (hR : horizonDirectResidue d N X Y ≠ 0) :
    ¬Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonUpperReflectedSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (-2*horizonDirectResidue d N X Y)) := by
  intro hh
  have he := tendsto_nhds_unique (horizon_upper_pia_reflected_residue d hVi N hN hQ X Y) hh
  apply hR
  linear_combination he

theorem horizon_upper_wrong_k_sign_rejected (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2)
    (X Y : ℝ) (hR : horizonDirectResidue d N X Y ≠ 0) :
    ¬Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonUpperReflectedSplitK d k X Y)
      (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 (Complex.I*horizonDirectResidue d N X Y)) := by
  intro hh
  have he := tendsto_nhds_unique (horizon_upper_pia_reflected_k_residue d hVi N hN hQ X Y) hh
  apply mul_ne_zero Complex.I_ne_zero hR
  linear_combination -(1/2:ℂ)*he

end RWZ
