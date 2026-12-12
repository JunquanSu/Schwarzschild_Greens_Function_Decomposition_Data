import RWZ.NonLatticeCutPoleEnergyActual

namespace RWZ.NonLatticeCutPole.Energy
open Set Filter Complex
open NegativeRadialEnergy
open scoped Topology

/-- Actual negative-infinity-normalized RW solution is never the regular
origin line. The comparison is an excluded conclusion, not a premise. -/
theorem actual_not_regular_origin {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) :
    ¬∃a : ℂ,
      ((value L β) =ᶠ[𝓝[<] (0:ℝ)] (fun r : ℝ=>a*originRegularPhysical L ((β:ℂ)/2) (r:ℂ))) ∧
      ((first L β) =ᶠ[𝓝[<] (0:ℝ)] (fun r : ℝ=>a*originRegularXState L ((β:ℂ)/2) (r:ℂ))) := by
  rintro ⟨a,hv,hf⟩
  have hr := actual_regular_endpoint_rows L ((β:ℂ)/2)
  apply actual_cannot_vanish_origin hL hN
  exact ⟨by simpa only [mul_zero] using (hr.1.const_mul a).congr' hv.symm,
    by simpa only [mul_zero] using (hr.2.const_mul a).congr' hf.symm⟩

end RWZ.NonLatticeCutPole.Energy
