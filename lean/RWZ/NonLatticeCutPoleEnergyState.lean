import RWZ.NonLatticeCutPoleLeftUnits
import RWZ.NegativeRadialEnergy

namespace RWZ.NonLatticeCutPole.Energy
open Set Filter Complex
open NegativeRadialEnergy
open scoped Topology

noncomputable def value (L : ℝ) (β : ℝ) (r : ℝ) : ℂ := Left.value L β (r:ℂ)
noncomputable def first (L : ℝ) (β : ℝ) (r : ℝ) : ℂ := Left.first L β (r:ℂ)

theorem actual_value_hasDeriv {L r : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) (hr : r<0) :
    HasDerivAt (value L β) ((jacobian r:ℂ)*first L β r) r := by
  have hd := (Left.value_hasDeriv hL hN
    (show (r:ℂ)∈NegativeRadialContinuation.domain from hr)).comp_ofReal
  simpa only [value,first,jacobian,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using hd

theorem actual_first_hasDeriv {L r : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) (hr : r<0) :
    HasDerivAt (first L β) ((jacobian r:ℂ)*((((β:ℝ)/2)^2+potential L r:ℝ):ℂ)*value L β r) r := by
  have hd := (Left.first_hasDeriv hL hN
    (show (r:ℂ)∈NegativeRadialContinuation.domain from hr)).comp_ofReal
  simpa only [value,first,jacobian,actual_potential_dictionary,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add,
    Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat] using hd

theorem actual_current_hasDeriv {L r : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) (hr : r<0) :
    HasDerivAt (current (value L β) (first L β))
      (jacobian r*(Complex.normSq (first L β r)+
        (((β:ℝ)/2)^2+potential L r)*Complex.normSq (value L β r))) r :=
  current_hasDeriv (actual_value_hasDeriv hL hN hr) (actual_first_hasDeriv hL hN hr)

end RWZ.NonLatticeCutPole.Energy
