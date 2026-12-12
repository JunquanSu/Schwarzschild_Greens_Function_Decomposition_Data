import RWZ.StaticResolventLimitReduction

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

/-- The unchanged actual full UHP quotient, as a proof-independent function.
Only its values at s>0 are physical inputs to the one-sided limit theorem;
no assertion is made about its totalized assigned value at s=0. -/
noncomputable def staticResolventPhysicalKernel (p : Parity) (ell : ℕ) (s x y : ℝ) : ℂ :=
  complexHorizonIN (physicalPotential p ell) (s:ℂ) (min x y)*
    complexHorizonIN (GreenKernel.reflectedPotential (physicalPotential p ell)) (s:ℂ) (-(max x y)) /
    wronskian (complexHorizonIN (physicalPotential p ell) (s:ℂ) 0)
      (deriv (complexHorizonIN (physicalPotential p ell) (s:ℂ)) 0)
      (complexHorizonIN (GreenKernel.reflectedPotential (physicalPotential p ell)) (s:ℂ) (-0))
      (deriv (fun z => complexHorizonIN (GreenKernel.reflectedPotential (physicalPotential p ell)) (s:ℂ) (-z)) 0)

theorem static_resolvent_actual_physical_value (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    staticResolventPhysicalKernel p ell s x y = upperPhysicalKernel p ell hell (s:ℂ) (by simpa using hs) x y := rfl

theorem static_resolvent_static_kernel_reduction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    staticInfinityGreen p ell hell x y =
      -(staticInfinityHorizon p ell (min x y):ℂ)*(staticInfinityHorizon p ell (max x y):ℂ)*
        (staticInfinityTail (staticInfinityHorizon p ell) (max x y):ℂ) := by
  rw [static_infinity_green_formula]
  unfold staticInfinityMode staticInfinityField
  push_cast
  have hn : (staticInfinityNormalization ell:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne'
  field_simp [hn]
  <;> ring

/-- ACTUAL physical full-kernel limit along positive real s=-ik, at every
finite real pair and both integer-ell physical parities. Local continuity,
tail domination and identification with the physical UP quotient are all
proved in this packet, with no origin-matching premise. -/
theorem static_resolvent_actual_full_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    Tendsto (fun s => staticResolventPhysicalKernel p ell s x y) (𝓝[>] (0:ℝ))
      (𝓝 (staticInfinityGreen p ell hell x y)) := by
  have h1 := ((static_resolvent_horizon_local_limit p ell hell (min x y)).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)).ofReal
  have h2 := ((static_resolvent_horizon_local_limit p ell hell (max x y)).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)).ofReal
  have ht := (static_resolvent_inverse_tail_limit p ell hell (max x y)).ofReal
  have h := (h1.neg.mul h2).mul ht
  rw [static_resolvent_static_kernel_reduction]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [static_resolvent_actual_physical_value p ell hell hs,static_resolvent_actual_kernel_reduction p ell hell hs]

end RWZ
