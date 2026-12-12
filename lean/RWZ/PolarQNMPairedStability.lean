import RWZ.PolarQNMPairedParity

namespace RWZ.PolarQNMPaired

/-- GENERIC instrument only. An actual RW half-order lower bound must be
proved separately before this lemma can be applied at exceptional times.
No actual polar convergence/divergence wrapper assumes these hypotheses. -/
theorem half_order_stability_instrument {u v w : ℂ} {R c C : ℝ}
    (hw : ‖w‖=1) (hR : 0<R) (hc : 0<c) (_hC : 0≤C)
    (hlarge : 2*C≤c*Real.sqrt R)
    (he : ‖u+w*v‖≤C/R) (hl : c/Real.sqrt R≤‖v‖) :
    c/(2*Real.sqrt R)≤‖u‖ := by
  have hs : 0<Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsmall : C/R≤c/(2*Real.sqrt R) := by
    apply (div_le_div_iff₀ hR (by positivity : 0<2*Real.sqrt R)).mpr
    have hm := mul_le_mul_of_nonneg_right hlarge hs.le
    nlinarith [Real.sq_sqrt hR.le]
  have ht := norm_sub_norm_le (-w*v) u
  rw [norm_mul,norm_neg,hw,one_mul] at ht
  have hid : -w*v-u= -(u+w*v) := by ring
  rw [hid,norm_neg] at ht
  have hd : c/Real.sqrt R=2*(c/(2*Real.sqrt R)) := by ring
  rw [hd] at hl
  linarith [he.trans hsmall]

end RWZ.PolarQNMPaired
