import RWZ.GreenKernelHorizonSplit
import RWZ.HorizonSplitResidueMeromorphic
import RWZ.HorizonSplitResidueCancellation
import RWZ.HorizonSplitResidueUpperModesBasic

namespace RWZ.GreenKernel.HorizonSplit
open Set Filter MeasureTheory
open scoped Topology

theorem pia_positive (N : ℕ) (hN : 0 < N) : 0 < (((N:ℂ)/2).re) := by
  simp only [Complex.div_ofNat_re,Complex.natCast_re]
  positivity

theorem pia_full_analytic (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    AnalyticAt ℂ (fun s => horizonUpperQuotient d.V s X Y) ((N:ℂ)/2) :=
  full_analytic d hVi hpos (pia_positive N hN) X Y

theorem pia_full_k_analytic (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    AnalyticAt ℂ (fun k => horizonUpperQuotient d.V (-Complex.I*k) X Y)
      (Complex.I*((N:ℂ)/2)) := by
  have ha := pia_full_analytic d hVi hpos N hN X Y
  have hi : -Complex.I*(Complex.I*((N:ℂ)/2)) = (N:ℂ)/2 := by
    simp only [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  have hl : AnalyticAt ℂ (fun k : ℂ => -Complex.I*k) (Complex.I*((N:ℂ)/2)) := by fun_prop
  rw [←hi] at ha
  exact ha.comp hl

theorem pia_eventually_positive (N : ℕ) (hN : 0 < N) :
    ∀ᶠ s in 𝓝[≠] ((N:ℂ)/2), 0 < s.re :=
  nhdsWithin_le_nhds (complex_horizon_halfplane_open.mem_nhds (pia_positive N hN))

/-- Equality is between the ACTUAL B/A split and a proved difference only
on a punctured neighborhood; it assigns no split value at the lattice point. -/
theorem pia_reflected_eventually_eq_difference (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (hpos : ∀ X, 0 ≤ d.V X)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    (fun s => horizonUpperReflectedSplit d s X Y) =ᶠ[𝓝[≠] ((N:ℂ)/2)]
      horizonReflectedDifference (fun s => horizonUpperQuotient d.V s X Y) d X Y := by
  filter_upwards [pia_eventually_positive N hN,horizon_upper_pia_eventually_nonresonant N]
    with s hs hn
  exact reflected_eq_full_sub_direct d hVi hpos hs hn X Y

theorem pia_reflected_meromorphic (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    MeromorphicAt (fun s => horizonUpperReflectedSplit d s X Y) ((N:ℂ)/2) := by
  have hh := horizon_reflected_meromorphic_if_full_regular _ d X Y _
    (pia_full_analytic d hVi hpos N hN X Y) (horizon_direct_pia_meromorphic d N hN X Y)
  exact hh.congr (pia_reflected_eventually_eq_difference d hVi hpos N hN X Y).symm

theorem pia_reflected_residue (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonUpperReflectedSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (-horizonDirectResidue d N X Y)) := by
  have hh := horizon_pia_reflected_residue_conditional _ d N hN X Y
    (pia_full_analytic d hVi hpos N hN X Y)
  apply hh.congr'
  filter_upwards [pia_reflected_eventually_eq_difference d hVi hpos N hN X Y] with s hs
  rw [hs]

/-- k=i*s contributes +i to the residue; since Res_s(reflected)=-R,
the actual reflected k-residue is -i*R. -/
theorem pia_reflected_k_residue (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonUpperReflectedSplitK d k X Y)
      (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 (-Complex.I*horizonDirectResidue d N X Y)) := by
  simpa only [horizonUpperReflectedSplitK,mul_neg,neg_mul] using horizon_residue_s_to_k _ _ _
    (pia_reflected_residue d hVi hpos N hN X Y)

theorem pia_full_residue_zero (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonUpperQuotient d.V s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 0) := by
  have hp : Tendsto (fun s : ℂ => s-(N:ℂ)/2) (𝓝[≠] ((N:ℂ)/2)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const ((N:ℂ)/2) :
      Tendsto (fun s : ℂ => s-(N:ℂ)/2) (𝓝[≠] ((N:ℂ)/2)) (𝓝 ((N:ℂ)/2-(N:ℂ)/2)))
  simpa only [zero_mul] using hp.mul
    ((pia_full_analytic d hVi hpos N hN X Y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem pia_split_sum_residue_zero (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*
      (horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y))
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 0) := by
  have hh := (horizon_direct_pia_residue d N hN X Y).add (pia_reflected_residue d hVi hpos N hN X Y)
  simp only [add_neg_cancel] at hh
  convert hh using 1
  funext s
  ring

theorem pia_split_sum_k_residue_zero (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*
      (horizonDirectSplitK d k X Y+horizonUpperReflectedSplitK d k X Y))
      (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 0) := by
  simpa only [horizonDirectSplitK,horizonUpperReflectedSplitK,mul_zero] using
    horizon_residue_s_to_k (fun s => horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y)
      ((N:ℂ)/2) 0 (pia_split_sum_residue_zero d hVi hpos N hN X Y)

/-- The punctured split sum has the actual full value as its limit. This
does not identify either assigned resonant split point value. -/
theorem pia_split_sum_limit (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun s => horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (horizonUpperQuotient d.V ((N:ℂ)/2) X Y)) := by
  have hh := (pia_full_analytic d hVi hpos N hN X Y).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={((N:ℂ)/2)}ᶜ))
  apply hh.congr'
  filter_upwards [pia_reflected_eventually_eq_difference d hVi hpos N hN X Y] with s hs
  rw [hs]
  unfold horizonReflectedDifference
  ring

theorem physical_expansion_nonneg (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    0 ≤ (horizonUpperModesExpansion p ell hell).V X := by
  rw [horizon_upper_modes_potential]
  exact ((physical_potential_properties p ell hell).2.2 X).le

theorem physical_all_N_residues (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*
      horizonUpperReflectedSplit (horizonUpperModesExpansion p ell hell) s X Y)
      (𝓝[≠] ((N:ℂ)/2))
      (𝓝 (-horizonDirectResidue (horizonUpperModesExpansion p ell hell) N X Y)) ∧
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*
      horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y)
      (𝓝[≠] (Complex.I*((N:ℂ)/2)))
      (𝓝 (-Complex.I*horizonDirectResidue (horizonUpperModesExpansion p ell hell) N X Y)) :=
  ⟨pia_reflected_residue _ (horizon_upper_modes_integrable p ell hell)
      (physical_expansion_nonneg p ell hell) N hN X Y,
   pia_reflected_k_residue _ (horizon_upper_modes_integrable p ell hell)
      (physical_expansion_nonneg p ell hell) N hN X Y⟩

theorem physical_all_N_cancellation (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    AnalyticAt ℂ (fun s => horizonUpperQuotient (physicalPotential p ell) s X Y) ((N:ℂ)/2) ∧
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*
      (horizonDirectSplitK (horizonUpperModesExpansion p ell hell) k X Y+
        horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y))
      (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 0) := by
  constructor
  · have hh := pia_full_analytic _ (horizon_upper_modes_integrable p ell hell)
      (physical_expansion_nonneg p ell hell) N hN X Y
    simpa only [horizon_upper_modes_potential] using hh
  · exact pia_split_sum_k_residue_zero _ (horizon_upper_modes_integrable p ell hell)
      (physical_expansion_nonneg p ell hell) N hN X Y

end RWZ.GreenKernel.HorizonSplit

#print axioms RWZ.GreenKernel.HorizonSplit.pia_reflected_residue
#print axioms RWZ.GreenKernel.HorizonSplit.pia_reflected_k_residue
#print axioms RWZ.GreenKernel.HorizonSplit.physical_all_N_cancellation
