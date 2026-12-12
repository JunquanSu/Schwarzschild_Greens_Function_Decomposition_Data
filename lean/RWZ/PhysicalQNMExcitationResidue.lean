import RWZ.PhysicalQNMExcitationRate
import RWZ.HorizonSplitResidueParameter

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- Simple-zero quotient instrument, using the actual derivative limit.
It says nothing about whether a zero exists. -/
theorem simple_quotient_residue {f g : ℂ → ℂ} {z d : ℂ}
    (hf : ContinuousAt f z) (hg : HasDerivAt g d z) (hz : g z = 0) (hd : d ≠ 0) :
    Tendsto (fun s : ℂ => (s-z)*(f s/g s)) (𝓝[≠] z) (𝓝 (f z/d)) := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hg).inv₀ hd
  simp only [slope_def_field,hz,sub_zero,inv_div] at ht
  have hh := (hf.tendsto.mono_left nhdsWithin_le_nhds).mul ht
  simpa only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hh

/-- Actual source+1 Green residue at an actual simple physical zero.
The sign is minus the paper excitation coefficient E=Aref/(2s Ainc'). -/
theorem selected_green_s_residue (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-sPole ell hell n)*ContinuedUP.green .axial ell hell 1 s X Y)
      (𝓝[≠] (sPole ell hell n))
      (𝓝 (-excitation ell hell (sPole ell hell n)*
        ContinuedUP.value .axial ell 1 (sPole ell hell n) X*
        ContinuedUP.value .axial ell 1 (sPole ell hell n) Y)) := by
  let z := sPole ell hell n
  have hb := (center_disk_plus_bank n z hf.mem_disk).2.2.1
  have hn := (PhysicalIncidence.H_rows_strict_analytic .axial ell hell (min X Y) 1 hb).1.continuousAt.mul
    (ContinuedUP.value_strict_analytic .axial ell hell (Or.inl rfl) (max X Y) z hb).continuousAt
  have hw := (actual_wronskian_analytic_root_disk ell hell n z hf.mem_disk).differentiableAt.hasDerivAt
  have ht := simple_quotient_residue hn hw hf.wronskian_zero hf.wronskian_simple
  have hc := (PhysicalIncidence.connection_rows .axial ell hell (Or.inl rfl)
    hf.frequency_nonzero hb.le (min X Y)).1
  rw [hf.incidence_zero,zero_mul,zero_add] at hc
  have he : ((ContinuedUP.incoming .axial ell hell z).value (min X Y)*
      ContinuedUP.value .axial ell 1 z (max X Y))/deriv (ContinuedUP.fullW .axial ell hell 1) z =
      -excitation ell hell z*ContinuedUP.value .axial ell 1 z X*ContinuedUP.value .axial ell 1 z Y := by
    rw [hc,hf.source_derivative_normalization]
    unfold excitation
    rcases le_total X Y with hxy | hyx
    · simp only [min_eq_left hxy,max_eq_right hxy]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
      ring
    · simp only [min_eq_right hyx,max_eq_left hyx]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
      ring
  rw [he] at ht
  exact ht

theorem selected_hatted_green_s_residue (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-sPole ell hell n)*ContinuedUP.green .axial ell hell 1 s X Y)
      (𝓝[≠] (sPole ell hell n))
      (𝓝 (hatB ell hell (realCenter n) (sPole ell hell n)*
        ContinuedUP.value .axial ell 1 (sPole ell hell n) X*
        ContinuedUP.value .axial ell 1 (sPole ell hell n) Y/
        (-2*sPole ell hell n*deriv (centeredFamily ell hell n) (sPole ell hell n)))) := by
  have he := excitation_eq_hatted ell hell width_pos hf.projector_admitted
    (center_disk_interior n hf.mem_disk) (center_disk_plus_bank n _ hf.mem_disk).2.2.1
    (regularizer_nonzero _ hf.plus_bank) hf.incidence_zero
  have ht := selected_green_s_residue ell hell n hf X Y
  rw [he] at ht
  convert ht using 1
  simp only [hattedExcitation,centeredFamily,family,div_eq_mul_inv,mul_inv_rev,inv_neg]
  ring

/-- Nonzero W on a deleted neighborhood is derived from its actual simple
zero, so the ordinary radial source jump remains +1 near this pole. -/
theorem selected_source_near_root (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (Y : ℝ) :
    ∀ᶠ s : ℂ in 𝓝[≠] (sPole ell hell n),
      derivWithin (fun X => ContinuedUP.green .axial ell hell 1 s X Y) (Ici Y) Y-
        derivWithin (fun X => ContinuedUP.green .axial ell hell 1 s X Y) (Iic Y) Y = 1 := by
  have ht := (actual_wronskian_analytic_root_disk ell hell n _ hf.mem_disk).differentiableAt.hasDerivAt.tendsto_nhdsNE
    hf.wronskian_simple
  rw [hf.wronskian_zero] at ht
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (0:ℂ), w ≠ 0 := self_mem_nhdsWithin
  exact (ht.eventually he).mono (fun s hs => ContinuedUP.green_source_jump .axial ell hell 1 s hs Y)

theorem selected_green_k_residue (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-kPole ell hell n)*ContinuedUP.green .axial ell hell 1 (-Complex.I*k) X Y)
      (𝓝[≠] (kPole ell hell n))
      (𝓝 (-Complex.I*excitation ell hell (sPole ell hell n)*
        ContinuedUP.value .axial ell 1 (sPole ell hell n) X*
        ContinuedUP.value .axial ell 1 (sPole ell hell n) Y)) := by
  convert horizon_residue_s_to_k (fun s => ContinuedUP.green .axial ell hell 1 s X Y)
    (sPole ell hell n) _ (selected_green_s_residue ell hell n hf X Y) using 1
  ring

/-- A SINGLE lower clockwise residue with Fourier normalization1/(2pi).
This exact orientation algebra is not a full contour inversion theorem. -/
theorem clockwise_time_weight (s E UX UY : ℂ) (T : ℝ) :
    (-Complex.I)*Complex.exp (-Complex.I*(Complex.I*s)*(T:ℂ))*(-Complex.I*E*UX*UY) =
      -Complex.exp (s*(T:ℂ))*E*UX*UY := by
  have he : -Complex.I*(Complex.I*s)*(T:ℂ) = s*(T:ℂ) := by simp [←mul_assoc]
  rw [he]
  ring_nf
  simp [Complex.I_sq]

end RWZ.PhysicalQNMExcitation
