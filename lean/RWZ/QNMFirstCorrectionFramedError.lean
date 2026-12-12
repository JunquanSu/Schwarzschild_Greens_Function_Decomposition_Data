import RWZ.QNMFirstCorrectionLongUnits

namespace RWZ.QNMFirstCorrection
open Real Complex

/-- Internal endpoint comparison. Actual consumers must prove both exact
dictionaries and every bound; no physical matching is encoded here. -/
theorem framed_operator_error
    (T G U A Fs Fe Gs Ge Is : RadialState →L[ℂ] RadialState)
    {R b f m g c k : ℝ} (hR : 0<R)
    (hb : 0≤b) (hf : 0≤f) (hm : 0≤m) (hg : 0≤g) (hc : 0≤c) (hk : 0≤k)
    (hactual : ∀v,T v=horizonCriticalTransferJ (Fe (U (Is (horizonCriticalTransferJ v)))))
    (hmodel : ∀w,G (horizonCriticalTransferJ (Gs w))=horizonCriticalTransferJ (Ge (A w)))
    (hinverse : ∀v,Fs (Is v)=v)
    (hI : ‖Is‖≤b) (hF : ‖Fe‖≤f) (hA : ‖A‖≤m) (hG : ‖G‖≤g)
    (hU : ‖U-A‖≤c/R) (hFs : ‖Fs-Gs‖≤k/R) (hFe : ‖Fe-Ge‖≤k/R) :
    ‖T-G‖≤((f*c+k*m+g*k)*b)/R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := Is (horizonCriticalTransferJ v)
  have hw : ‖w‖≤b*‖v‖ := by
    exact (Is.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hI (norm_nonneg _)).trans_eq
      (by rw [horizon_critical_transfer_J_norm]))
  have hreconstruct : horizonCriticalTransferJ (Fs w)=v := by
    dsimp [w]
    rw [hinverse,horizon_critical_transfer_J_twice]
  have hidecomp : (T-G) v=
      horizonCriticalTransferJ (Fe ((U-A) w))+
      horizonCriticalTransferJ ((Fe-Ge) (A w))+
      G (horizonCriticalTransferJ ((Gs-Fs) w)) := by
    rw [ContinuousLinearMap.sub_apply,hactual]
    change horizonCriticalTransferJ (Fe (U w))-G v=_
    conv_lhs => rw [←hreconstruct]
    simp only [ContinuousLinearMap.sub_apply,map_sub,map_add]
    rw [hmodel]
    abel
  have hu : ‖(U-A) w‖≤(c/R)*(b*‖v‖) :=
    ((U-A).le_opNorm w).trans (mul_le_mul hU hw (norm_nonneg _) (by positivity))
  have ha : ‖A w‖≤m*(b*‖v‖) :=
    (A.le_opNorm w).trans (mul_le_mul hA hw (norm_nonneg _) hm)
  have hs : ‖(Gs-Fs) w‖≤(k/R)*(b*‖v‖) :=
    ((Gs-Fs).le_opNorm w).trans (mul_le_mul (by simpa only [norm_sub_rev] using hFs) hw
      (norm_nonneg _) (by positivity))
  have he : ‖(Fe-Ge) (A w)‖≤(k/R)*(m*(b*‖v‖)) :=
    ((Fe-Ge).le_opNorm _).trans (mul_le_mul hFe ha (norm_nonneg _) (by positivity))
  have h1 : ‖horizonCriticalTransferJ (Fe ((U-A) w))‖≤f*((c/R)*(b*‖v‖)) := by
    rw [horizon_critical_transfer_J_norm]
    exact (Fe.le_opNorm _).trans (mul_le_mul hF hu (norm_nonneg _) hf)
  have h2 : ‖horizonCriticalTransferJ ((Fe-Ge) (A w))‖≤(k/R)*(m*(b*‖v‖)) := by
    rwa [horizon_critical_transfer_J_norm]
  have h3 : ‖G (horizonCriticalTransferJ ((Gs-Fs) w))‖≤g*((k/R)*(b*‖v‖)) := by
    exact (G.le_opNorm _).trans (mul_le_mul hG
      (by simpa only [horizon_critical_transfer_J_norm] using hs) (norm_nonneg _) hg)
  rw [hidecomp]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by ring))

end RWZ.QNMFirstCorrection
