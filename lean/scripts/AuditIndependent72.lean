import YangEvenCuts.TransportDensityCovariance
import YangEvenCuts.TransportLocalUniform
import YangEvenCuts.TransportGaussianHat
import YangEvenCuts.TransportDensityVariation
import Lean.Util.CollectAxioms
open Lean Elab Command

/-! Audit every declaration in the project namespace and every private
declaration originating in a YangEvenCuts module. This is not a proof
premise and does not bypass the Lean kernel. -/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut n : Nat := 0
  let mut p : Nat := 0
  for (name, info) in env.constants do
    if name.toString.startsWith "YangEvenCuts." ||
        name.toString.startsWith "_private.YangEvenCuts." then
      n := n+1
      if info.isTheorem then p := p+1
      let axioms ← Lean.collectAxioms name
      if axioms.any (fun a => !allowed.contains a) then
        throwError "Forbidden axiom in {name}: {axioms}"
      logInfo m!"PASS {name}: {axioms}"
  logInfo m!"All {n} project declarations ({p} theorem declarations) passed the allowed-axiom audit."
