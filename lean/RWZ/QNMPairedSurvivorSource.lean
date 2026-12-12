import RWZ.QNMPairedSurvivorDictionary
import RWZ.QNMFirstRadialResidue

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- The finite algebra model is exactly the frozen ACTUAL source-residue
model. No new radial solution or endpoint normalization is introduced. -/
theorem source_model_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {s : ℂ}
    (hs : s≠0) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    QNMFirstRadialResidue.firstResidueModel ell (realCenter n) s X Y=
      QNMResidueAllPositions.leading n X Y*(-(realCenter n:ℂ)/s)*
        radialRatio ell (negCount X Y) n (s-PhysicalQNM.center n) := by
  have heta : (QNMFirstRadialResidue.eta ell (realCenter n):ℂ)=
      1-(QNMFirstCorrection.alpha ell:ℂ)*eps n := by
    rw [QNMFirstRadialResidue.eta_cast]
    rfl
  rcases lt_or_gt_of_ne hX with hx|hx <;> rcases lt_or_gt_of_ne hY with hy|hy
  · rw [QNMFirstRadialResidue.first_residue_negative ell hell _ _ hx hy,
      QNMResidueAllPositions.leading_negative n hx hy]
    rw [negative_model_dictionary n hs (QNMFirstRadialResidue.eta_complex_nonzero ell hell _)]
    simp only [negCount,if_pos hx,if_pos hy,Nat.reduceAdd,radialRatio,heta]
  · rw [QNMFirstRadialResidue.first_residue_cross ell hell _ _ hx hy,
      QNMResidueAllPositions.leading_cross n hx hy,cross_model_dictionary n hs]
    simp only [negCount,if_pos hx,if_neg (not_lt.mpr hy.le),Nat.reduceAdd,radialRatio]
  · rw [QNMFirstRadialResidue.first_residue_reciprocal,QNMFirstRadialResidue.first_residue_cross ell hell _ _ hy hx,
      QNMResidueAllPositions.leading_reciprocal n X Y,QNMResidueAllPositions.leading_cross n hy hx,cross_model_dictionary n hs]
    simp only [negCount,if_neg (not_lt.mpr hx.le),if_pos hy,Nat.reduceAdd,radialRatio]
  · rw [QNMFirstRadialResidue.first_residue_positive ell _ _ hx hy,
      QNMResidueAllPositions.leading_positive n hx hy,positive_model_dictionary n hs]
    simp only [negCount,if_neg (not_lt.mpr hx.le),if_neg (not_lt.mpr hy.le),Nat.reduceAdd,radialRatio,heta]

/-- Centered time model keeps the true root phase throughout its exact
source-model dictionary. -/
theorem centered_source_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {X Y : ℝ}
    (hX : X≠0) (hY : Y≠0) (T : ℝ) (hs : sPole ell hell n≠0) :
    centeredModel ell hell n X Y T=
      Complex.exp (-Complex.I*(height:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*
        Complex.exp ((sPole ell hell n-PhysicalQNM.center n)*((T-(|X|+|Y|):ℝ):ℂ))*
          ((realCenter n:ℂ)*QNMFirstRadialResidue.firstResidueModel ell (realCenter n) (sPole ell hell n) X Y) := by
  rw [source_model_dictionary ell hell n hs hX hY,centeredModel,
    PhysicalQNMPaired.allLeadingMode,PhysicalQNMPaired.leadingMode,relativeModel,
    QNMResidueAllPositions.leading,PhysicalQNMPaired.center_target_first,PhysicalQNMPaired.center_target_first]
  simp only [PhysicalQNMPaired.geometryWeight,Complex.ofReal_mul,rootDelta]
  ring

end RWZ.QNMPairedSurvivor
