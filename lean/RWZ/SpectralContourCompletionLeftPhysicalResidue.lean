import RWZ.SpectralContourCompletionLeftReflected

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

theorem left_pole_coordinates (η : ℝ) (N : ℕ) :
    (leftPole η N).re=0 ∧ (leftPole η N).im=η*(N:ℝ)/2 := by simp [leftPole]

/-- Physical bank-only boundary limit of the EXISTING coefficient-defined
left reflection, at EVERY positive N. Its complex germ was constructed
and identified; no invalid opposite-bank continuation is used. -/
theorem actual_left_reflected_physical_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) (N : ℕ) (hN : 0<N) :
    Tendsto (fun k : ℂ=>(k-leftPole 1 N)*leftReflectedIntegrand p ell hell σ T X Y k)
      (𝓝[{k : ℂ|0≤σ*k.re ∧ k≠leftPole 1 N}] (leftPole 1 N))
      (𝓝 (-((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y))) := by
  let a := leftPole 1 N
  let S : Set ℂ := {k : ℂ|0≤σ*k.re ∧ k≠a}
  have hf : 𝓝[S] a≤𝓝[≠] a := nhdsWithin_mono _ (fun _ hk=>hk.2)
  have hi : 0<a.im := by
    rw [(left_pole_coordinates 1 N).2]
    simpa only [one_mul] using half_pos (show (0:ℝ)<(N:ℝ) by exact_mod_cast hN)
  have hU : ∀ᶠk : ℂ in 𝓝[S] a,0<k.im :=
    nhdsWithin_le_nhds (Complex.continuous_im.continuousAt.eventually (eventually_gt_nhds hi))
  have hfreq : -I*a=(N:ℂ)/2 := by
    dsimp [a,leftPole]
    ring_nf
    simp
    ring
  have ht := horizon_linear_parameter_tendsto (-I) a (neg_ne_zero.mpr I_ne_zero)
  rw [hfreq] at ht
  have hM : ∀ᶠk : ℂ in 𝓝[S] a,HorizonNonresonant (-(-I*k)) :=
    (ht.eventually (horizon_upper_pia_eventually_nonresonant N)).filter_mono hf
  apply ((actual_left_reflected_upper_residue p ell hell T X Y N hN).mono_left hf).congr'
  filter_upwards [hU,hM,self_mem_nhdsWithin] with k hk hm hS
  have hn : HorizonNonresonant (-I*k) :=
    (positive_parameter_nonresonant (-I*k) (by simpa using hk)).2
  rw [actual_left_reflected_germ_eq p ell hell hσ T X Y hk hS.1 hn hm]

end RWZ.SpectralContourCompletion
