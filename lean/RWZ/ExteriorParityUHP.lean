import RWZ.ExteriorParityDomain

namespace RWZ
open Set Filter Complex ExteriorJost GreenKernel
open scoped Topology
set_option maxHeartbeats 1800000

/-- Both actual UP rows on the genuine UHP overlap, after multiplication
by gamma-s. Division appears only inside the old ordinary UHP theorem,
with its explicit nonzero factor discharged on the strict bank. -/
theorem exterior_parity_up_overlap (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 < (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*RightJost.value .polar ell σ s X =
      RightJost.first .axial ell σ s X+physicalDarbouxU (multipoleL ell) X*RightJost.value .axial ell σ s X ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*RightJost.first .polar ell σ s X =
      (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        RightJost.value .axial ell σ s X+physicalDarbouxU (multipoleL ell) X*RightJost.first .axial ell σ s X := by
  let L := multipoleL ell
  let γ : ℂ := darbouxGamma L
  let R := Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
    (physical_potential_properties .axial ell hell).2.1 (physical_potential_properties .axial ell hell).1
  let Z := Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
    (physical_potential_properties .polar ell hell).2.1 (physical_potential_properties .polar ell hell).1
  have hn : γ-s ≠ 0 := exterior_parity_strict_factor hd _
  have hR := upper_kernel_up_unit hs (physical_potential_properties .axial ell hell).2.1
    (physical_potential_properties .axial ell hell).1
  have hZ := upper_kernel_up_unit hs (physical_potential_properties .polar ell hell).2.1
    (physical_potential_properties .polar ell hell).1
  have he := physical_up_state_parity (multipole_L_bound ell hell) s hs hn R Z hR.1 hR.2 hZ.1 hZ.2
  have hv (x : ℝ) : (γ-s)*Z.value x = darbouxWave (physicalDarbouxU L) R.value x := by
    have hh := (div_eq_iff hn).mp (congrFun he x)
    linear_combination -hh
  have hef : (fun x => (γ-s)*Z.value x) = darbouxWave (physicalDarbouxU L) R.value := funext hv
  have hZd := (Z.hasDeriv_value X).const_mul (γ-s)
  rw [hef] at hZd
  have hD := hZd.unique (physical_darboux_classical_first (multipole_L_bound ell hell) s R X)
  have hr := RightJost.physical_up_state .axial ell hell hσ hs hd.le hX
  have hz := RightJost.physical_up_state .polar ell hell hσ hs hd.le hX
  rw [hr.1,hr.2,hz.1,hz.2]
  constructor
  · exact hv X
  · convert hD using 1
    dsimp [γ,L]
    ring_nf
    simp only [Complex.I_sq]
    ring

end RWZ
