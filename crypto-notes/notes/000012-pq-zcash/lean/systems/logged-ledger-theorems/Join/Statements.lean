import Join.Theft
import Join.KitBuilt
import Join.RowTable
import Join.ShortLink
import Join.ApprovalKind
import Join.SingleSlotSixRounds
import Join.ApprovalHashLinear
import Join.LayoutHypotheses
import Join.KeccakGates
import Join.ShapeFits
import Join.RoundErrors
import Ledger.Toy
import Ledger.Restore
import Ledger.ByteEncoding
import Join.TreeOperations
import Join.PressInstance
import Join.ToyGame
import Join.SaltAndKey
import Join.HashLinearRows
import Join.ClosedNodeType
import Join.KitConsistent
import Join.ShortHeaders
import Join.AllPremisesMet
import Join.BuiltWithoutCensus
import Join.SealTop
import Join.WideSpec
import Join.FlatStageMean
import Join.WordReads
import Join.SingleSlotProves
import Join.FourTypeKitWorks
import Join.WideOneUsedRows
import Join.PairContents
import Join.WideKitPair
import Join.SealMet
import Join.RaidBytes
import Join.CompiledCompleteness
import Join.SealGroupApproval
import Join.SealNest
import BranchLedger.RulesOnBytes
import Join.RaidPremises
import Join.NamedSlices
import Join.WideNamedSlices
import Join.TiedBounds
import Join.RefusedChallenges
import Join.ExactTables
import Join.WholeNode
import Join.CellTypesExist
import Join.WeightsToBounds
import Join.GamePins
/-! Index of the statements. -/
namespace LoggedLedger.StatementIndex
/-- The built system: types and weights. -/
alias built_ok := Kit.Built.ok
alias node_four := EightOK.ty
alias node_one := OneOK.ty
alias wide_node_sound := eight_rounds
alias pool_nonneg := WitnessLedger.Par.View.pool_nonneg
alias as_logged := WitnessLedger.Par.View.as_logged
alias spend_logged := WitnessLedger.Par.View.logged
alias restore := WitnessLedger.Par.restore
/-- From genesis, on any moves, the pruned validator gives the verdicts of one that keeps everything and undoes no deeper. -/
theorem pruning {W : Type} {P : WitnessLedger.Par W} (δ : ℕ) (ops : List (WitnessLedger.Par.Op P)) :
    WitnessLedger.Par.verdicts (WitnessLedger.Par.St.step δ) P.st0 ops = WitnessLedger.Par.verdicts (WitnessLedger.Par.fullStep δ) (0, 0, [], []) ops :=
  WitnessLedger.Par.same_verdicts δ ops _ _ _ (WitnessLedger.Par.rep0 δ)
alias pruning_trail := WitnessLedger.Par.trail_ok
alias link_count := WitnessLedger.Real.short_real
/-- Operations on objects. -/
alias op_join := Reads.Pass.join
alias op_merge := Reads.Pass.merge
alias op_cut := Reads.Pass.cut
alias op_block := Reads.Pass.block
/-- Instances. -/
alias all_met := NarrowNodeRig.Tow.all_met
alias node_closes := NarrowNodeRig.Tow.closes
alias toy_ledger := WitnessLedger.Toy.toy
alias toy_run := WitnessLedger.Toy.run
open TapeTheorems TapeTheorems.CompiledLine
alias stage1_spec := LoggedLedger.stage1_spec
alias stage1_hold := crows_hold
alias lists_tabled := NarrowNodeRig.Rig.Kind.exact
alias draw_covers := Drw.cov
/-- The kit of four types works. -/
alias kit_works := NarrowNodeRig.Full.works
alias stage1_mean := LoggedLedger.stage1_mean
/-- The seal inside. -/
alias sealed_spec := LoggedLedger.sealed_spec
alias kappa_in_game := Game.kappa
alias seal_reader := Frame.Cells.Calls.reader
alias seal_rounds := Lists.rows_safe
alias seal_log := Wires.log_bound
alias seal_types := Types.lists
alias seal_plan := GroupPlan.plan
alias seal_plan_rows := GroupPlan.plan_rows
alias seal_program := Prg.of
alias seal_calls := Sq.wires
alias seal_no_labels := built_like
alias seal_one_table := built_one
alias seal_steps := Seal.Plan.steps_rbr
alias seal_tower := Seal.Plan.tower_rbr
alias seal_entries := Seal.ents_hold
alias seal_gates := Seal.gates
/-- The seal works; thin types. -/
alias seal_thin := HL.prg_eq
alias seal_perm := Kec.kp_eq
alias seal_closes := Types.closes
alias seal_complete := Closer.complete
alias seal_verifiers := built_shuts
alias seal_formats := exists_fmt
alias seal_closer := Types.closer_closes
alias seal_met := NarrowNodeRig.Tow.seal_met
/-- Theft and freezing on the specified calls; assumptions in the mean. -/
alias raid_bytes := Frame.raid_bytes
alias raid_stuck := Raid.stuck_case
alias spec_mean := LoggedLedger.spec_mean
alias branch_pruned := BranchLedgers.Rules.pruned
alias branch_trail := BranchLedgers.Par.trail_ok
alias branch_strict := BranchLedgers.Rules.stricter_rule
alias branch_pause := BranchLedgers.Rules.pause
alias branch_spec := BranchTops.spec_mean
/-- The programs of heads, full items and tops, thin or batched, and their readers. -/
alias seal_net := netProg_rows
alias seal_shape := Frame.Cut.prog_shape
alias seal_name := Frame.name_iff
alias seal_tie := Frame.tie
alias seal_open := Frame.LeafFmt.opens
alias seal_heads := Frame.heads_named
alias seal_lows := Frame.lows_named
alias seal_full := Frame.full_named
alias seal_tops := Frame.tops_named
alias seal_kinds := Frame.cells_exist
alias seal_leaves := NarrowNodeRig.Rig.leaf_cuts
alias seal_low := low_exists
alias seal_stages := Stages.of
alias seal_sites := GroupPlan.no_inj
alias branch_restore := BranchLedgers.Par.restore
alias branch_theft := BranchTops.raid_bytes
alias branch_stuck := BranchTops.Raid.stuck_case
/-- A seal that the verifier accepts over a merged top, a head and a pair. -/
alias seal_nest := NarrowNodeRig.Full.nest
alias branch_seam := BranchLedgers.Rules.seam
/-- Slices named; premises met. -/
alias drawn_named := NarrowNodeRig.drawn_named
alias named_met := NarrowNodeRig.Full.named_met
alias mixed_tabled := WideNodeRig.Rig.Mix.exact
alias both_built := WideNodeRig.Rig.Both.built
alias both_spec := WideNodeRig.Rig.both_spec
/-- The same for any slices that are the parse of the word. -/
alias both_parsed := WideNodeRig.Rig.both_parsed
/-- Widths tied to the work factors, and any reader that is sound round by round. -/
alias both_tied := WideNodeRig.Rig.both_tied
alias both_unsized := WideNodeRig.Rig.both_unsized
alias stage1_tied := LoggedLedger.stage1_tied
alias sealed_tied := LoggedLedger.sealed_tied
/-- The same against an oracle that refuses more answers than grinding does. -/
alias refused_same := Loose.Told.same
alias both_refused := WideNodeRig.Rig.both_refused
alias unsized_refused := WideNodeRig.Rig.unsized_refused
alias sealed_refused := LoggedLedger.sealed_refused
alias stage1_refused := LoggedLedger.stage1_refused
/-- In the mean over the constants; theft. -/
alias both_mean := WideNodeRig.Rig.both_mean
alias both_raid := WideNodeRig.Rig.both_raid
alias both_theft := WideNodeRig.Rig.both_theft
/-- What the budgets, the oracle, the validator, the events and the rows mean. -/
alias costs_calls := Wp.costs_calls
alias costs_exist := Wp.costs_exist
alias oracle_answers := Wp.val_two
alias device_budget := Pw.budget
alias branch_budget := BranchTops.Pw.budget
alias pruning_drops := WitnessLedger.Par.drops
alias events_occur := WitnessLedger.Toy.events
alias branch_surplus := BranchLedgers.Par.View.sup_one
alias unproved_breaks := Bare.bad_unproved
alias unproved_exists := LoggedLedger.unproved_exists
alias figures := LoggedLedger.figures
alias own_witness := WitnessLedger.Par.witness_built
end LoggedLedger.StatementIndex
#print axioms LoggedLedger.StatementIndex.built_ok
#print axioms LoggedLedger.StatementIndex.node_four
#print axioms LoggedLedger.StatementIndex.node_one
#print axioms LoggedLedger.StatementIndex.wide_node_sound
#print axioms LoggedLedger.StatementIndex.pool_nonneg
#print axioms LoggedLedger.StatementIndex.as_logged
#print axioms LoggedLedger.StatementIndex.spend_logged
#print axioms LoggedLedger.StatementIndex.restore
#print axioms LoggedLedger.StatementIndex.pruning
#print axioms LoggedLedger.StatementIndex.pruning_trail
#print axioms LoggedLedger.StatementIndex.link_count
#print axioms LoggedLedger.StatementIndex.op_join
#print axioms LoggedLedger.StatementIndex.op_merge
#print axioms LoggedLedger.StatementIndex.op_cut
#print axioms LoggedLedger.StatementIndex.op_block
#print axioms LoggedLedger.StatementIndex.all_met
#print axioms LoggedLedger.StatementIndex.node_closes
#print axioms LoggedLedger.StatementIndex.toy_ledger
#print axioms LoggedLedger.StatementIndex.toy_run
#print axioms LoggedLedger.StatementIndex.stage1_spec
#print axioms LoggedLedger.StatementIndex.stage1_hold
#print axioms LoggedLedger.StatementIndex.lists_tabled
#print axioms LoggedLedger.StatementIndex.draw_covers
#print axioms LoggedLedger.StatementIndex.kit_works
#print axioms LoggedLedger.StatementIndex.stage1_mean
#print axioms LoggedLedger.StatementIndex.sealed_spec
#print axioms LoggedLedger.StatementIndex.kappa_in_game
#print axioms LoggedLedger.StatementIndex.seal_reader
#print axioms LoggedLedger.StatementIndex.seal_rounds
#print axioms LoggedLedger.StatementIndex.seal_log
#print axioms LoggedLedger.StatementIndex.seal_types
#print axioms LoggedLedger.StatementIndex.seal_plan
#print axioms LoggedLedger.StatementIndex.seal_plan_rows
#print axioms LoggedLedger.StatementIndex.seal_program
#print axioms LoggedLedger.StatementIndex.seal_calls
#print axioms LoggedLedger.StatementIndex.seal_no_labels
#print axioms LoggedLedger.StatementIndex.seal_one_table
#print axioms LoggedLedger.StatementIndex.seal_steps
#print axioms LoggedLedger.StatementIndex.seal_tower
#print axioms LoggedLedger.StatementIndex.seal_entries
#print axioms LoggedLedger.StatementIndex.seal_gates
#print axioms LoggedLedger.StatementIndex.seal_thin
#print axioms LoggedLedger.StatementIndex.seal_perm
#print axioms LoggedLedger.StatementIndex.seal_closes
#print axioms LoggedLedger.StatementIndex.seal_complete
#print axioms LoggedLedger.StatementIndex.seal_verifiers
#print axioms LoggedLedger.StatementIndex.seal_formats
#print axioms LoggedLedger.StatementIndex.seal_closer
#print axioms LoggedLedger.StatementIndex.seal_met
#print axioms LoggedLedger.StatementIndex.raid_bytes
#print axioms LoggedLedger.StatementIndex.raid_stuck
#print axioms LoggedLedger.StatementIndex.spec_mean
#print axioms LoggedLedger.StatementIndex.branch_pruned
#print axioms LoggedLedger.StatementIndex.branch_trail
#print axioms LoggedLedger.StatementIndex.branch_strict
#print axioms LoggedLedger.StatementIndex.branch_pause
#print axioms LoggedLedger.StatementIndex.branch_spec
#print axioms LoggedLedger.StatementIndex.seal_net
#print axioms LoggedLedger.StatementIndex.seal_shape
#print axioms LoggedLedger.StatementIndex.seal_name
#print axioms LoggedLedger.StatementIndex.seal_tie
#print axioms LoggedLedger.StatementIndex.seal_open
#print axioms LoggedLedger.StatementIndex.seal_heads
#print axioms LoggedLedger.StatementIndex.seal_lows
#print axioms LoggedLedger.StatementIndex.seal_full
#print axioms LoggedLedger.StatementIndex.seal_tops
#print axioms LoggedLedger.StatementIndex.seal_kinds
#print axioms LoggedLedger.StatementIndex.seal_leaves
#print axioms LoggedLedger.StatementIndex.seal_low
#print axioms LoggedLedger.StatementIndex.seal_stages
#print axioms LoggedLedger.StatementIndex.seal_sites
#print axioms LoggedLedger.StatementIndex.branch_restore
#print axioms LoggedLedger.StatementIndex.branch_theft
#print axioms LoggedLedger.StatementIndex.branch_stuck
#print axioms LoggedLedger.StatementIndex.seal_nest
#print axioms LoggedLedger.StatementIndex.branch_seam
#print axioms LoggedLedger.StatementIndex.drawn_named
#print axioms LoggedLedger.StatementIndex.named_met
#print axioms LoggedLedger.StatementIndex.mixed_tabled
#print axioms LoggedLedger.StatementIndex.both_built
#print axioms LoggedLedger.StatementIndex.both_spec
#print axioms LoggedLedger.StatementIndex.both_parsed
#print axioms LoggedLedger.StatementIndex.both_tied
#print axioms LoggedLedger.StatementIndex.both_unsized
#print axioms LoggedLedger.StatementIndex.stage1_tied
#print axioms LoggedLedger.StatementIndex.sealed_tied
#print axioms LoggedLedger.StatementIndex.refused_same
#print axioms LoggedLedger.StatementIndex.both_refused
#print axioms LoggedLedger.StatementIndex.unsized_refused
#print axioms LoggedLedger.StatementIndex.sealed_refused
#print axioms LoggedLedger.StatementIndex.stage1_refused
#print axioms LoggedLedger.StatementIndex.both_mean
#print axioms LoggedLedger.StatementIndex.both_raid
#print axioms LoggedLedger.StatementIndex.both_theft
#print axioms LoggedLedger.StatementIndex.costs_calls
#print axioms LoggedLedger.StatementIndex.costs_exist
#print axioms LoggedLedger.StatementIndex.oracle_answers
#print axioms LoggedLedger.StatementIndex.device_budget
#print axioms LoggedLedger.StatementIndex.branch_budget
#print axioms LoggedLedger.StatementIndex.pruning_drops
#print axioms LoggedLedger.StatementIndex.events_occur
#print axioms LoggedLedger.StatementIndex.branch_surplus
#print axioms LoggedLedger.StatementIndex.unproved_breaks
#print axioms LoggedLedger.StatementIndex.unproved_exists
#print axioms LoggedLedger.StatementIndex.figures
#print axioms LoggedLedger.StatementIndex.own_witness
