import RWZ.ExteriorCriticalReturnQnPIA
import RWZ.PIAEndpointClassificationControls
import RWZ.PIAExteriorControls

namespace RWZ.RightJost
open Real Complex Set Filter MeasureTheory intervalIntegral ExteriorCriticalReturn
open scoped Topology

/-- ACTUAL physical PIA ultraviolet front: ordinary convergence together
with nonabsolute convergence. The high-strength estimate is now proved
from the returned physical UP family, not a caller premise. -/
theorem pia_actual_front_convergence (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    ∃ a : ℝ, 0<a ∧ (∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in a..B,piaCutDensity p ell ν X Y (X+Y)) atTop (𝓝 l)) ∧
      ¬ IntegrableOn (fun ν => piaCutDensity p ell ν X Y (X+Y)) (Ioi a) := by
  obtain ⟨ν0,Cq,_,hCq,hq⟩ := actual_qn_asymptotic p ell hell
  exact ⟨max 1 ν0,zero_lt_one.trans_le (le_max_left _ _),
    pia_endpoint_improper_given_strength p ell hell hX hY hCq.le hq,
    pia_endpoint_not_absolute_given_strength p ell hell hX hY hCq.le hq⟩

/-- ACTUAL physical PIA integral beyond the front fails the ordinary
improper-integral test for every positive lower cutoff. No origin is included. -/
theorem pia_actual_exterior_divergence (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T a : ℝ} (hX : 0<X) (hY : 0<Y) (hT : X+Y<T) (ha : 0<a) :
    ¬ ∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in a..B,piaCutDensity p ell ν X Y T) atTop (𝓝 l) := by
  obtain ⟨ν0,Cq,_,hCq,hq⟩ := actual_qn_asymptotic p ell hell
  have hd : 0<T-(X+Y) := sub_pos.mpr hT
  have h := pia_exterior_not_improper_given_strength p ell hell hX hY hd hCq.le ha hq
  simpa only [add_sub_cancel] using h

/-- ACTUAL strict side of the same ultraviolet classification. The
positive cutoff and zero-frequency issue are kept explicit. -/
theorem pia_actual_strict_absolute (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : 0<X) (hY : 0<Y) (hT : T<X+Y) :
    IntegrableOn (fun ν => piaCutDensity p ell ν X Y T) (Ioi 1) :=
  pia_high_integrable p ell hell hX hY hT

end RWZ.RightJost
