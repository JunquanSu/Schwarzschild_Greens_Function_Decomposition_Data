import RWZ.HorizonSplitResidue

namespace RWZ
open Set Filter
open scoped Topology

/-- Actual direct product meromorphy, including zero-residue resonances.
This is a germ statement and says nothing about the assigned pole value. -/
theorem horizon_direct_pia_meromorphic (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    MeromorphicAt (fun s => horizonDirectSplit d s X Y) ((N:ℂ)/2) := by
  have hp : 0 < (((N:ℂ)/2).re) := by simp; exact_mod_cast hN
  have hr := (horizon_canonical_positive_analytic d (min X Y) _ hp).meromorphicAt
  have hm : MeromorphicAt (fun s => canonicalHorizon d (-s) (max X Y)) ((N:ℂ)/2) := by
    have hc := canonical_horizon_meromorphic d N hN (max X Y)
    have h := horizon_meromorphic_linear_comp (-1) ((N:ℂ)/2) (by norm_num)
      (by simpa only [neg_one_mul,neg_div] using hc)
    simpa only [neg_one_mul] using h
  have hd : AnalyticAt ℂ (fun s : ℂ => -2*s) ((N:ℂ)/2) := by fun_prop
  exact (hr.mul' hm).div' hd.meromorphicAt

theorem horizon_direct_nia_meromorphic (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    MeromorphicAt (fun s => horizonDirectSplit d s X Y) (-(N:ℂ)/2) := by
  have hp : 0 < (((N:ℂ)/2).re) := by simp; exact_mod_cast hN
  have hr := canonical_horizon_meromorphic d N hN (min X Y)
  have hm : AnalyticAt ℂ (fun s => canonicalHorizon d (-s) (max X Y)) (-(N:ℂ)/2) := by
    have hneg : AnalyticAt ℂ (fun s : ℂ => -s) (-(N:ℂ)/2) := by fun_prop
    have h := horizon_canonical_positive_analytic d (max X Y) ((N:ℂ)/2) hp
    have he : -(-(N:ℂ)/2) = (N:ℂ)/2 := by ring
    rw [←he] at h
    exact h.comp hneg
  have hd : AnalyticAt ℂ (fun s : ℂ => -2*s) (-(N:ℂ)/2) := by fun_prop
  exact (hr.mul' hm.meromorphicAt).div' hd.meromorphicAt

theorem horizon_direct_k_meromorphic (d : PhysicalHorizonExpansion) (X Y : ℝ) (s0 : ℂ)
    (hs : MeromorphicAt (fun s => horizonDirectSplit d s X Y) s0) :
    MeromorphicAt (fun k => horizonDirectSplitK d k X Y) (Complex.I*s0) := by
  have he : (-Complex.I)*(Complex.I*s0) = s0 := by
    rw [←mul_assoc,show (-Complex.I)*Complex.I=(1:ℂ) by simp,one_mul]
  exact horizon_meromorphic_linear_comp (-Complex.I) (Complex.I*s0) (by simp) (by rwa [he])

theorem horizon_direct_pia_k_meromorphic (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    MeromorphicAt (fun k => horizonDirectSplitK d k X Y) (Complex.I*((N:ℂ)/2)) :=
  horizon_direct_k_meromorphic d X Y _ (horizon_direct_pia_meromorphic d N hN X Y)

theorem horizon_direct_nia_k_meromorphic (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    MeromorphicAt (fun k => horizonDirectSplitK d k X Y) (Complex.I*(-(N:ℂ)/2)) :=
  horizon_direct_k_meromorphic d X Y _ (horizon_direct_nia_meromorphic d N hN X Y)

end RWZ
