import RWZ.PhysicalIncidenceDiskControls
import RWZ.HorizonHattedLatticeBounds

/-! Gap-free algebra for a physical regularized horizon. The physical
consumers below discharge both eigenstate equations and determinant -2;
this algebra never divides by a Floquet gap. -/
namespace RWZ.PhysicalIncidenceProjector
open Set Filter Metric GreenKernel
open scoped Topology

/-- Independent Cramer derivation. A repeated eigenvalue is allowed. -/
theorem e1_projector (P : RadialState →L[ℂ] RadialState) (H V : RadialState)
    (mu nu : ℂ) (hdet : horizonStateDet H V = -2)
    (hH : P H = mu • H) (hV : P V = nu • V) :
    P (1,0)-nu • ((1,0):RadialState) = (-(V.2/2)*(mu-nu)) • H := by
  have hd : horizonStateDet H V ≠ 0 := by rw [hdet]; norm_num
  have he := horizon_state_cramer H V ((1,0):RadialState) hd
  have hp := horizon_state_eigen_decomposition P H V ((1,0):RadialState) mu nu hd hH hV
  rw [hdet] at hp he
  simp only [horizonStateDet,Prod.fst,Prod.snd,one_mul,zero_mul,sub_zero,zero_sub] at hp he
  rw [hp,he]
  apply Prod.ext <;> simp only [
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,Prod.fst,Prod.snd,one_mul,zero_mul,sub_zero,zero_sub] <;> ring

theorem e1_regularized (P : RadialState →L[ℂ] RadialState) (H V : RadialState)
    (mu nu : ℂ) (hmu : mu ≠ 0) (hV2 : V.2 ≠ 0)
    (hdet : horizonStateDet H V = -2)
    (hH : P H = mu • H) (hV : P V = nu • V) :
    (-2/(mu*V.2)) • (P (1,0)-nu • ((1,0):RadialState)) = (1-nu/mu) • H := by
  rw [e1_projector P H V mu nu hdet hH hV,smul_smul]
  congr 1
  field_simp [hmu,hV2]
  ring

end RWZ.PhysicalIncidenceProjector

#print axioms RWZ.PhysicalIncidenceProjector.e1_regularized
