import RWZ.OriginRadialLogStates

namespace RWZ.OriginRadialLog
open Complex

/-- Exact Cramer coordinates in the actual local frame. No zero-free premise
for an unknown physical field is used. -/
theorem actual_cramer_rows (L : ℝ) (ν : ℂ) (T : ℂ→ℂ) {r : ℂ}
    (h0 : r≠0) (ha : originRegularSum L ν r≠0) (h f : ℂ) :
    let a := RWZ.wronskian h f (basisValue L ν T r) (basisFirst L ν T r)
    let b := RWZ.wronskian (originRegularPhysical L ν r) (originRegularXState L ν r) h f
    h=a*originRegularPhysical L ν r+b*basisValue L ν T r ∧
    f=a*originRegularXState L ν r+b*basisFirst L ν T r := by
  dsimp
  have hw := actual_ordered_wronskian L ν T h0 ha
  constructor
  · calc
      h = h*RWZ.wronskian (originRegularPhysical L ν r) (originRegularXState L ν r)
        (basisValue L ν T r) (basisFirst L ν T r) := by rw [hw,mul_one]
      _ = _ := by unfold RWZ.wronskian;ring
  · calc
      f = f*RWZ.wronskian (originRegularPhysical L ν r) (originRegularXState L ν r)
        (basisValue L ν T r) (basisFirst L ν T r) := by rw [hw,mul_one]
      _ = _ := by unfold RWZ.wronskian;ring

/-- Vanishing regular-column Wronskian is precisely the regular line in the
actual local two-row frame, including fields with a value node. -/
theorem actual_regular_line_iff (L : ℝ) (ν : ℂ) (T : ℂ→ℂ) {r : ℂ}
    (h0 : r≠0) (ha : originRegularSum L ν r≠0) (h f : ℂ) :
    RWZ.wronskian (originRegularPhysical L ν r) (originRegularXState L ν r) h f=0 ↔
    ∃a : ℂ,h=a*originRegularPhysical L ν r ∧ f=a*originRegularXState L ν r := by
  constructor
  · intro hb
    have hc := actual_cramer_rows L ν T h0 ha h f
    dsimp at hc
    rw [hb,zero_mul,zero_mul,add_zero,add_zero] at hc
    exact ⟨_,hc⟩
  · rintro ⟨a,rfl,rfl⟩
    unfold RWZ.wronskian
    ring

end RWZ.OriginRadialLog
