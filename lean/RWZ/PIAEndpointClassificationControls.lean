import RWZ.PIAEndpointClassification

namespace RWZ.RightJost
open Set MeasureTheory

theorem pia_classification_control_cosine :
    ¬ IntegrableOn (fun ν : ℝ => Real.cos (2*Real.pi*ν)/ν) (Ioi 1) :=
  cosine_over_x_not_integrable (by norm_num) (by positivity)

theorem pia_classification_control_RW :
    ¬ IntegrableOn (piaEndpointLeading .axial) (Ioi 1) :=
  pia_endpoint_leading_not_integrable .axial (by norm_num)

theorem pia_classification_control_Z :
    ¬ IntegrableOn (piaEndpointLeading .polar) (Ioi 1) :=
  pia_endpoint_leading_not_integrable .polar (by norm_num)

theorem pia_classification_control_ordered (p : Parity) :
    ∃ l : ℂ, Filter.Tendsto (fun B : ℝ => ∫ ν in (1:ℝ)..B, piaEndpointLeading p ν)
      Filter.atTop (nhds l) := pia_endpoint_leading_improper p (by norm_num)

end RWZ.RightJost
