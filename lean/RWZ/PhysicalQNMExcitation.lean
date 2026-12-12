import RWZ.PhysicalQNMExcitationRadial

/-! Actual RW excitation and source-normalized Green residues. Fixed
positive observer/source positions; actual selected roots and actual N1/
radial estimates are consumed. No all-time paired-sum claim is made. -/
namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros
open scoped Topology

structure ExcitationFacts (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y C : ℝ) : Prop where
  incidence_zero : PhysicalIncidence.Ainc .axial ell hell 1 (sPole ell hell n) = 0
  incidence_simple : deriv (PhysicalIncidence.Ainc .axial ell hell 1) (sPole ell hell n) ≠ 0
  frequency_nonzero : sPole ell hell n ≠ 0
  plus_bank : (sPole ell hell n).im < 0
  excitation_error : ‖excitation ell hell (sPole ell hell n)-centerLeading n‖ ≤
    C/(realCenter n*Real.sqrt (realCenter n))
  radial_residue_error :
    ‖Complex.exp (sPole ell hell n*((X+Y:ℝ):ℂ))*residueValue ell hell n X Y+centerLeading n‖ ≤
      C/(realCenter n*Real.sqrt (realCenter n))
  s_residue : Tendsto (fun s : ℂ => (s-sPole ell hell n)*ContinuedUP.green .axial ell hell 1 s X Y)
    (𝓝[≠] (sPole ell hell n)) (𝓝 (residueValue ell hell n X Y))
  k_residue : Tendsto (fun k : ℂ => (k-kPole ell hell n)*ContinuedUP.green .axial ell hell 1 (-Complex.I*k) X Y)
    (𝓝[≠] (kPole ell hell n)) (𝓝 (Complex.I*residueValue ell hell n X Y))
  source_jump : ∀ᶠ s : ℂ in 𝓝[≠] (sPole ell hell n),
    derivWithin (fun Z => ContinuedUP.green .axial ell hell 1 s Z Y) (Ici Y) Y-
      derivWithin (fun Z => ContinuedUP.green .axial ell hell 1 s Z Y) (Iic Y) Y = 1
  hatted_normalization : excitation ell hell (sPole ell hell n) =
    hatB ell hell (realCenter n) (sPole ell hell n)/
      (2*sPole ell hell n*deriv (centeredFamily ell hell n) (sPole ell hell n))

/-- Final physical consumer: every sufficiently large ACTUAL selected
simple RW pole has the explicit excitation/radial-residue leading rate,
source+1 and both frequency-residue normalizations. No desired error or
physical root premise is retained. -/
theorem actual_qnm_excitation_ready (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n → ExcitationFacts ell hell n X Y C := by
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Ne,Ce,hCe,hE⟩ := actual_center_excitation_rate ell hell
  obtain ⟨Ng,Cg,_hCg,hG⟩ := actual_normalized_radial_residue_rate ell hell hX hY
  refine ⟨max Nr (max Ne Ng),max Ce Cg,lt_of_lt_of_le hCe (le_max_left _ _),?_⟩
  intro n hn
  have hnr : Nr ≤ n := (le_max_left _ _).trans hn
  have hne : Ne ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hng : Ng ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hf := hroot n hnr
  have hRp := realCenter_pos n
  have hd : 0 ≤ realCenter n*Real.sqrt (realCenter n) := by positivity
  have he := (hE n hne).trans (div_le_div_of_nonneg_right (le_max_left Ce Cg) hd)
  have hg := (hG n hng).trans (div_le_div_of_nonneg_right (le_max_right Ce Cg) hd)
  have hhat := excitation_eq_hatted ell hell width_pos hf.projector_admitted
    (center_disk_interior n hf.mem_disk) (center_disk_plus_bank n _ hf.mem_disk).2.2.1
    (regularizer_nonzero _ hf.plus_bank) hf.incidence_zero
  refine ⟨hf.incidence_zero,hf.incidence_simple,hf.frequency_nonzero,hf.plus_bank,he,hg,
    selected_green_s_residue ell hell n hf X Y,?_,selected_source_near_root ell hell n hf Y,hhat⟩
  convert selected_green_k_residue ell hell n hf X Y using 1
  dsimp [residueValue]
  ring

theorem realCenter_index_rate (n : ℕ) (hn : 1 ≤ n) :
    1/(realCenter n*Real.sqrt (realCenter n)) ≤ 4/((n:ℝ)*Real.sqrt (n:ℝ)) := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hRp := realCenter_pos n
  have hnn : (n:ℝ) ≤ 2*realCenter n := by unfold realCenter; linarith
  have hsqrt : Real.sqrt (n:ℝ) ≤ 2*Real.sqrt (realCenter n) := by
    have h := Real.sqrt_le_sqrt (show (n:ℝ) ≤ 4*realCenter n by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at h
    have h4 : Real.sqrt (4:ℝ) = 2 := by
      rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rwa [h4] at h
  apply (div_le_div_iff₀ (by positivity : 0 < realCenter n*Real.sqrt (realCenter n))
    (by positivity : 0 < (n:ℝ)*Real.sqrt (n:ℝ))).mpr
  have h := mul_le_mul hnn hsqrt (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*realCenter n)
  nlinarith

/-- Literal n^(-3/2) version of both quantitative physical remainders. -/
theorem actual_index_excitation_rates (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖excitation ell hell (sPole ell hell n)-centerLeading n‖ ≤ C/((n:ℝ)*Real.sqrt (n:ℝ)) ∧
      ‖Complex.exp (sPole ell hell n*((X+Y:ℝ):ℂ))*residueValue ell hell n X Y+centerLeading n‖ ≤
        C/((n:ℝ)*Real.sqrt (n:ℝ)) := by
  obtain ⟨N0,C,hC,hb⟩ := actual_qnm_excitation_ready ell hell hX hY
  refine ⟨max N0 1,4*C,by positivity,?_⟩
  intro n hn
  have hN : N0 ≤ n := (le_max_left _ _).trans hn
  have h1 : 1 ≤ n := (le_max_right _ _).trans hn
  have he : C/(realCenter n*Real.sqrt (realCenter n)) ≤ 4*C/((n:ℝ)*Real.sqrt (n:ℝ)) := by
    convert mul_le_mul_of_nonneg_left (realCenter_index_rate n h1) hC.le using 1 <;> ring
  exact ⟨((hb n hN).excitation_error).trans he,((hb n hN).radial_residue_error).trans he⟩

end RWZ.PhysicalQNMExcitation
