import YangEvenCuts.V3SharpYangB26
import Lean.Util.FoldConsts
open Lean Elab Command
set_option maxHeartbeats 0
/-! Independently trace endpoint dependencies, rejecting any use of the restricted
v2 final results as a black box. This audit is not a proof premise. -/
run_cmd do
  let env ← getEnv
  let forbidden : Array Name := #[
    `YangEvenCuts.sharp_yang_triple,
    `YangEvenCuts.sharp_yang_wedge_ordered,
    `YangEvenCuts.sharp_yang_all_permutations,
    `YangEvenCuts.sharp_yang_wedge_all_permutations,
    `YangEvenCuts.sharp_yang_B26,
    `YangEvenCuts.rigidity_all_max,
    `YangEvenCuts.rigidity_bad_sequence,
    `YangEvenCuts.pairMode_middle_eventual,
    `YangEvenCuts.wickPrimitive_bound_eventual,
    `YangEvenCuts.transport_near_eventual,
    `YangEvenCuts.transport_comparison_eventual,
    `YangEvenCuts.transport_nearmax_eventual,
    `YangEvenCuts.subset_grade_return_eventual_all,
    `YangEvenCuts.rigidity_all_coordinate]
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[
    `YangEvenCuts.v3Sharp_yang_triple,
    `YangEvenCuts.sharp_yang_v3_wedge_all_permutations,
    `YangEvenCuts.sharp_yang_v3_B26]
  let mut i := 0
  while i < queue.size do
    let name := queue[i]!
    i := i+1
    if visited.contains name then continue
    visited := visited.insert name
    if forbidden.contains name then
      throwError "Restricted v2 endpoint in v3 dependencies: {name}"
    if let some ci := env.find? name then
      for d in ci.getUsedConstantsAsSet do
        if !visited.contains d then queue := queue.push d
  logInfo m!"PASS: {visited.size} transitive declarations; no restricted v2 endpoint in unrestricted v3 proof."
