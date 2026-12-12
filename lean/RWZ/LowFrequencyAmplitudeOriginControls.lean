import RWZ.LowFrequencyAmplitudeOrigin

namespace RWZ

theorem low_frequency_amplitude_origin_planted_static_line :
    ∃ C : ℂ, ((3:ℂ),(6:ℂ))=C • ((1:ℂ),(2:ℂ)) := by
  exact low_frequency_amplitude_state_collinear (by intro h; have := congrArg Prod.fst h; norm_num at this)
    (by norm_num [wronskian])

theorem low_frequency_amplitude_origin_wrong_line_rejected :
    wronskian (1:ℂ) 2 3 7 ≠ 0 := by norm_num [wronskian]

theorem low_frequency_amplitude_origin_planted_scalar_cancel (C z K : ℂ) (hC : C ≠ 0) (hK : K ≠ 0) :
    C*z/(-C*K) = -z/K := by field_simp [hC,hK]; ring

theorem low_frequency_amplitude_origin_wrong_factor_rejected :
    (3:ℂ)*7/(-(3:ℂ)*5) ≠ -(2:ℂ)*7/5 := by norm_num

end RWZ
