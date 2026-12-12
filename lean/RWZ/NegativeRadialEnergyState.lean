import RWZ.NegativeRadialEnergyFlux

namespace RWZ.NegativeRadialEnergy
open Set Filter Complex
open scoped Topology

noncomputable def value (L : ℝ) (N : ℕ) (r : ℝ) : ℂ := NegativeRadialContinuation.value L N (r:ℂ)
noncomputable def first (L : ℝ) (N : ℕ) (r : ℝ) : ℂ := NegativeRadialContinuation.first L N (r:ℂ)

theorem actual_value_hasDeriv {L r : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (hr : r<0) :
    HasDerivAt (value L N) ((jacobian r:ℂ)*first L N r) r := by
  have hd := (NegativeRadialContinuation.value_hasDeriv hL hN
    (show (r:ℂ)∈NegativeRadialContinuation.domain from hr)).comp_ofReal
  simpa only [value,first,jacobian,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using hd

theorem actual_first_hasDeriv {L r : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (hr : r<0) :
    HasDerivAt (first L N) ((jacobian r:ℂ)*((((N:ℝ)/2)^2+potential L r:ℝ):ℂ)*value L N r) r := by
  have hd := (NegativeRadialContinuation.first_hasDeriv hL hN
    (show (r:ℂ)∈NegativeRadialContinuation.domain from hr)).comp_ofReal
  simpa only [value,first,jacobian,actual_potential_dictionary,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add,
    Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat] using hd

theorem actual_current_hasDeriv {L r : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (hr : r<0) :
    HasDerivAt (current (value L N) (first L N))
      (jacobian r*(Complex.normSq (first L N r)+
        (((N:ℝ)/2)^2+potential L r)*Complex.normSq (value L N r))) r :=
  current_hasDeriv (actual_value_hasDeriv hL hN hr) (actual_first_hasDeriv hL hN hr)

end RWZ.NegativeRadialEnergy
