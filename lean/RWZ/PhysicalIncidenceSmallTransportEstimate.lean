import RWZ.PhysicalIncidenceSmallTransportGeometry
import RWZ.PhysicalIncidenceSmallTransportFree

namespace RWZ.PhysicalIncidenceSmallTransport
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

noncomputable def variationConstant (K : ℝ) : ℝ :=
  (1+Real.exp 8)*(Real.exp 4*(2*Real.exp (8+4*K)+1)/2)
noncomputable def columnConstant (K : ℝ) : ℝ := Real.exp 4*variationConstant K*(4*K)

theorem column_error {V : ℝ → ℝ} (hVc : Continuous V) {K a R : ℝ} {s σ : ℂ}
    (hK : 0 ≤ K) (hV : ∀ X ∈ Icc (-1:ℝ) 1, |V X| ≤ K)
    (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) (hσ : σ=1 ∨ σ=-1) :
    ‖(flow V s (-(1/R)) (1/R)-free s (2/R)) (1,σ)‖ ≤ columnConstant K/R^2 := by
  obtain ⟨hR1,_,hs0,_,_⟩ := disk_control ha hR hs
  let F := fun t => flow V s (-(1/R)) (point R t) (1,σ)
  let q := fun t => (F t).1
  let p := fun t => σ*(F t).2
  let w := fun t => σ*weight V s R t
  let k := σ*((2/R:ℝ):ℂ)*s
  have hσ2 : σ*σ=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖σ‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hw : Continuous w := continuous_const.mul (weight_continuous hVc s R)
  have hq (t : ℝ) : HasDerivAt q (k*p t) t := by
    have hd : HasDerivAt q ((((2/R:ℝ):ℂ)*s)*(F t).2) t :=
      (flow_rescaled_hasDerivAt hVc hs0 R t (1,σ)).fst
    convert hd using 1
    dsimp [k,p]
    calc
      σ*↑(2/R)*s*(σ*(F t).2) = (σ*σ)*(↑(2/R)*s*(F t).2) := by ring
      _ = _ := by rw [hσ2,one_mul]
  have hp (t : ℝ) : HasDerivAt p (k*q t+w t*q t) t := by
    have hd : HasDerivAt (fun u => (F u).2)
        ((((2/R:ℝ):ℂ)*s)*(F t).1+weight V s R t*(F t).1) t :=
      (flow_rescaled_hasDerivAt hVc hs0 R t (1,σ)).snd
    convert hd.const_mul σ using 1
    dsimp [k,q,w,F,weight]
    ring
  have hq0 : q 0=1 := by simp [q,F,point,flow_initial V hs0]
  have hp0 : p 0=1 := by simpa [p,F,point,flow_initial V hs0] using hσ2
  have hk : |k.re| ≤ 4 := coefficient_bound ha hR hs hσ
  have hm (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : (∫ t in (0:ℝ)..u, ‖w t‖) ≤ 4*K :=
    (partial_mass_bound hVc hK hV ha hR hs hσ hu).trans
      (div_le_self (by positivity) (by nlinarith : 1 ≤ R^2))
  have hv := horizon_critical_outer_leg_unit_variation (a:=4) (B:=1) (D:=4*K) hw hq hp hq0 hp0
    (by norm_num) hk (by norm_num : (0:ℝ) ≤ 1) le_rfl hm
  have hv' : ‖q 1/Complex.exp (k*(1:ℂ))-1‖ ≤ variationConstant K*(∫ t in (0:ℝ)..1, ‖w t‖) ∧
      ‖p 1/Complex.exp (k*(1:ℂ))-1‖ ≤ variationConstant K*(∫ t in (0:ℝ)..1, ‖w t‖) := by
    simpa only [variationConstant,mul_one,Complex.ofReal_one,show (2:ℝ)*4=8 by norm_num] using hv
  have hc : 0 ≤ variationConstant K := by unfold variationConstant; positivity
  have hm1 : (∫ t in (0:ℝ)..1, ‖w t‖) ≤ 4*K/R^2 :=
    partial_mass_bound hVc hK hV ha hR hs hσ ⟨by norm_num,le_rfl⟩
  have herr := mul_le_mul_of_nonneg_left hm1 hc
  have he := ExteriorMatchingEndpoint.free_phase_bound (by norm_num : (0:ℝ)≤4) hk
    (by norm_num : (0:ℝ)≤1) (le_rfl : (1:ℝ)≤1)
  have h1 := horizon_critical_outer_leg_relative_to_absolute (Complex.exp_ne_zero _)
    (hv'.1.trans herr) he
  have h2 := horizon_critical_outer_leg_relative_to_absolute (Complex.exp_ne_zero _)
    (hv'.2.trans herr) he
  have hr2 : ‖(F 1).2-σ*Complex.exp (k*(1:ℂ))‖ = ‖p 1-Complex.exp (k*(1:ℂ))‖ := by
    have hid : (F 1).2-σ*Complex.exp (k*(1:ℂ)) = σ*(p 1-Complex.exp (k*(1:ℂ))) := by
      dsimp [p]
      rw [mul_sub,←mul_assoc σ σ,hσ2,one_mul]
    rw [hid,norm_mul,hσn,one_mul]
  have hpoint : point R 1 = 1/R := by unfold point; ring
  have hphase : k*(1:ℂ) = (σ*s)*((2/R:ℝ):ℂ) := by dsimp [k]; ring
  change max ‖_‖ ‖_‖ ≤ _
  simp only [ContinuousLinearMap.sub_apply,free_column s σ (2/R) hσ,Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd]
  have h1' : ‖(flow V s (-(1/R)) (1/R) (1,σ)).1-Complex.exp ((σ*s)*((2/R:ℝ):ℂ))‖ ≤
      columnConstant K/R^2 := by
    convert h1 using 1
    · simp only [q,F,hpoint,hphase]
    · dsimp [columnConstant]
      norm_num
      ring
  have h2' : ‖(flow V s (-(1/R)) (1/R) (1,σ)).2-σ*Complex.exp ((σ*s)*((2/R:ℝ):ℂ))‖ ≤
      columnConstant K/R^2 := by
    rw [←hr2] at h2
    convert h2 using 1
    · simp only [F,hpoint,hphase]
    · dsimp [columnConstant]
      norm_num
      ring
  exact max_le h1' h2'

/-- Actual physical whole-disk two-row operator error. The compact
potential bound and the constant C are theorem OUTPUTS, not inputs. -/
theorem physical_operator_error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a R : ℝ) (s : ℂ), 0 ≤ a → 2*(a+1) ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖flow (physicalPotential p ell) s (-(1/R)) (1/R)-free s (2/R)‖ ≤ C/R^2 := by
  obtain ⟨K,hK,hb⟩ := physical_compact_bound p ell hell
  refine ⟨2*columnConstant K,by unfold columnConstant variationConstant; positivity,?_⟩
  intro a R s ha hR hs
  have hc : 0 ≤ columnConstant K/R^2 := by unfold columnConstant variationConstant; positivity
  have h := horizon_critical_outer_leg_opnorm_from_columns _ hc
    (column_error (physical_potential_properties p ell hell).1 hK.le hb ha hR hs (Or.inl rfl))
    (column_error (physical_potential_properties p ell hell).1 hK.le hb ha hR hs (Or.inr rfl))
  exact h.trans_eq (by ring)

end RWZ.PhysicalIncidenceSmallTransport

#print axioms RWZ.PhysicalIncidenceSmallTransport.physical_operator_error
