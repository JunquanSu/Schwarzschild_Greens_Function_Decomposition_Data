import RWZ
import Lean.Util.CollectAxioms

#check RWZ.StrictRetardedDecomposition.actual_strict_time_decomposition
#check RWZ.SpectralContourCompletion.actual_full_circular_QNM_spectral_identity
#check RWZ.SpectralContourCompletion.actual_left_regionII_inverse
#check RWZ.RightOuterCircle.actual_right_regionII_inverse

-- Lean traverses the proof dependencies, including private auxiliary proofs.
run_elab do
  let env ← Lean.getEnv
  let names ← env.constants.foldM (init := (#[] : Array Lean.Name)) fun ns n ci => do
    if ci.isTheorem && n.toString.startsWith "RWZ." then pure (ns.push n) else pure ns
  unless names.size == 13418 do
    throwError "Unexpected project theorem count: {names.size}"
  let (_, state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unapproved axiom: {ax}"
  Lean.logInfo m!"PASS: {names.size} RWZ theorem declarations; axioms {state.axioms.toList}"
