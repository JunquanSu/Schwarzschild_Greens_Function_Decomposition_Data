import RWZ.BesselFramePerturbationFinite
import RWZ.BesselUnitConnectionStrips

/-! New disjoint affine path prefix. All actual Bessel definitions and
the entire lifted LHP chart are imported unchanged from the frozen packet. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

def BesselAffineFrameStrip (z : ℂ) : Prop := z.re ∈ Icc (-2 : ℝ) (-(1 / 2 : ℝ))

noncomputable def besselAffineFramePoint (z0 d : ℂ) (t : ℝ) : ℂ := z0 + d * (t : ℂ)

noncomputable def besselAffineFramePhysicalX (R t : ℝ) : ℂ :=
  Real.pi * Complex.I + (1 - Complex.I * (t : ℂ)) / (R : ℂ)

noncomputable def besselAffineFrameDiskPoint (s : ℂ) (R t : ℝ) : ℂ :=
  (s / (R : ℂ)) * (1 - Complex.I * (t : ℂ))

noncomputable def besselAffineFrameDiskTangent (s : ℂ) (R : ℝ) : ℂ :=
  -Complex.I * s / (R : ℂ)

theorem bessel_affine_frame_strip_reflected_slit {z : ℂ} (hz : BesselAffineFrameStrip z) :
    -z ∈ Complex.slitPlane := by
  apply Or.inl
  change 0 < -z.re
  linarith [hz.2]

theorem bessel_affine_frame_disk_point_affine (s : ℂ) (R t : ℝ) :
    besselAffineFrameDiskPoint s R t = besselAffineFramePoint (s / (R : ℂ)) (besselAffineFrameDiskTangent s R) t := by
  unfold besselAffineFrameDiskPoint besselAffineFramePoint besselAffineFrameDiskTangent
  ring

theorem bessel_affine_frame_disk_point_physical (s : ℂ) (R t : ℝ) :
    besselAffineFrameDiskPoint s R t = s * (besselAffineFramePhysicalX R t - Real.pi * Complex.I) := by
  unfold besselAffineFrameDiskPoint besselAffineFramePhysicalX
  ring

end RWZ
