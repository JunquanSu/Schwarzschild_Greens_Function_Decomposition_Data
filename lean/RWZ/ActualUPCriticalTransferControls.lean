import RWZ.ActualUPCriticalTransferTerminal

namespace RWZ
open Complex

theorem actual_UP_critical_control_value :
    (actualUPCriticalPlaneState 0).1=1+2*Complex.I := by
  simp [actualUPCriticalPlaneState]

theorem actual_UP_critical_control_derivative :
    (actualUPCriticalPlaneState 0).2=-1+2*Complex.I := by
  simp [actualUPCriticalPlaneState]

theorem actual_UP_critical_control_reflected_nonzero : (2*Complex.I:ℂ)≠0 := by
  norm_num

theorem actual_UP_critical_control_state_rows_distinct :
    (actualUPCriticalPlaneState 0).1≠(actualUPCriticalPlaneState 0).2 := by
  rw [actual_UP_critical_control_value,actual_UP_critical_control_derivative]
  intro he
  have hr := congrArg Complex.re he
  norm_num at hr

theorem actual_UP_critical_control_wrong_coordinates :
    actualUPCriticalModelCoordinates≠(-2*Complex.I,-1) := by
  intro he
  have hi := congrArg (fun v : RadialState => v.1.im) he
  norm_num [actualUPCriticalModelCoordinates] at hi

end RWZ
