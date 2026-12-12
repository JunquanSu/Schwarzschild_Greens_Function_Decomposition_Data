import RWZ.HorizonRadialCompanionPhase
import RWZ.HorizonRadialCompanionAnalytic

namespace RWZ.HorizonRadialCompanion
open Complex

theorem actual_upper_principal_rows (L : ℝ) (s : ℂ) {q : ℂ} (hi : 0<q.im) :
    value L s upperLog q=value L s Complex.log q ∧ first L s upperLog q=first L s Complex.log q := by
  simp only [value,first,upper_log_overlap hi,and_self]

theorem actual_lower_principal_rows (L : ℝ) (s : ℂ) {q : ℂ} (hi : q.im<0) :
    value L s lowerLog q=value L s Complex.log q ∧ first L s lowerLog q=first L s Complex.log q := by
  simp only [value,first,lower_log_overlap hi,and_self]

end RWZ.HorizonRadialCompanion
