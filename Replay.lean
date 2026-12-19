module

import Lean
import Lean.Replay

/-!
Recheck the project declarations using Lean's kernel in an environment
containing just the external dependencies. This uses the same Lean kernel.
-/

open Lean

private def proofModule (n : Name) : Bool := (`Connected).isPrefixOf n || n == `Solution

private def results : List Name :=
  [`CS.two_sum,
   `CS.balanced_sums,
   `CS.split_sum,
   `CS.moved_sum,
   `CS.pair_drop,
   `CS.balance_sum,
   `CS.clone_bound,
   `CS.correction_antitone,
   `CS.correction,
   `CS.mem_sets_iff,
   `CS.mem_sets_two,
   `CS.m_two,
   `CS.Q_two,
   `CS.cap_le,
   `CS.cap_multi_eq,
   `CS.deletion,
   `CS.delete_witness,
   `CS.edit_witness,
   `CS.dominate,
   `CS.gap_two,
   `CS.edge_z_two,
   `CS.edge_degree_sum,
   `CS.edge_degree_eq,
   `CS.degree_cube_gap,
   `CS.edge_turan_lower,
   `CS.edge_z_exists,
   `CS.edge_z_bounded,
   `CS.edits,
   `CS.edit_lower,
   `CS.Z_gap,
   `CS.gap_large,
   `CS.labelled_gap,
   `CS.score_iso,
   `CS.edges_iso,
   `CS.multi_degree,
   `CS.sum_part,
   `CS.sum_multi,
   `CS.multi_degree_sum,
   `CS.degrees_balanced,
   `CS.turan_colors,
   `CS.colors_balanced,
   `CS.multi_degree_lower,
   `CS.centred_identity,
   `CS.upper_weight,
   `CS.centred_le,
   `CS.m_le,
   `CS.upper_score,
   `CS.turan_nonneg,
   `CS.multi_Z_bound,
   `CS.bipartite_witness,
   `CS.sharpness,
   `CS.parts_two,
   `CS.edges_multi_two,
   `CS.weight_multi_two,
   `CS.score_multi_two,
   `CS.sharp_stability,
   `CS.stability_of_gap,
   `CS.gap_constant_pos,
   `CS.lower_transfer,
   `CS.edge_deficit_pos,
   `CS.unique_of_lower,
   `CS.admissible,
   `CS.gap_bound,
   `CS.maximum,
   `CS.optimal_constant,
   `CS.stability,
   `CS.optimal_stability_order]

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Solution
  -- The private part subsumes the public interface and retains the actual proof terms.
  let full ← importModules #[{ module := root }] {} (level := .private)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut deps : NameSet := {}
  let mut count := 0
  for mod in full.header.modules, data in full.header.moduleData do
    if mod.module == `Challenge then throw <| IO.userError "Solution depends on Challenge"
    if !proofModule mod.module then continue
    unless mod.hasData && mod.importAll && data.isModule do
      throw <| IO.userError s!"Missing full module data for {mod.module}"
    count := count + 1
    for imp in data.imports do
      if !proofModule imp.module then deps := deps.insert imp.module
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsupported declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project postulate {ci.name}"
      decls := decls.insert ci.name ci
  let imports := deps.toList.toArray.map fun n => ({ module := n } : Import)
  let base ← importModules imports {} (level := .private)
  for mod in base.header.moduleNames do
    if proofModule mod then throw <| IO.userError s!"Unexpected project import {mod}"
  IO.println s!"Project modules: {count}. Distinct declarations: {decls.size}."
  IO.println "Replaying declarations in a fresh dependency environment..."
  let checked ← base.toKernelEnv.replay decls
  for (n, _) in decls do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Missing after replay: {n}"
  for n in results do
    unless decls.contains n && (checked.find? n).isSome && !base.contains n do
      throw <| IO.userError s!"Failed to replay {n}"
    IO.println s!"  OK  {n}"
  IO.println "Kernel replay passed."
