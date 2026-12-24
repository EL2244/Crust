-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

/-- [table_vrf::chain_tree::Layout]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[discriminant isize]
inductive chain_tree.Layout where
| Consecutive : chain_tree.Layout
| Interleaved : chain_tree.Layout

/-- [table_vrf::types::Slot]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Slot := Std.U32

/-- [table_vrf::chains::Position]
    Source: 'designs/d-hash/rust/src/chains.rs' -/
structure chains.Position where
  chain : Std.U32
  step : Std.U32

/-- [table_vrf::node::Node]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.Node (W : Type) := Array W 8#usize

/-- [table_vrf::types::Seed]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Seed := node.Node Std.U32

/-- [table_vrf::merkle::Tree]
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
structure merkle.Tree (N : Type) where
  nodes : alloc.vec.Vec N

/-- [table_vrf::chains::CachedChain]
    Source: 'designs/d-hash/rust/src/chains.rs' -/
structure chains.CachedChain where
  chain : Std.U32
  secrets : alloc.vec.Vec (node.Node Std.U32)

/-- [table_vrf::chains::Chains]
    Source: 'designs/d-hash/rust/src/chains.rs' -/
structure chains.Chains where
  seed : types.Seed
  length : Std.U32
  tree : merkle.Tree (node.Node Std.U32)
  cached : chains.CachedChain

/-- [table_vrf::chain_tree::SecretKey]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
structure chain_tree.SecretKey where
  chains : table_vrf.chains.Chains
  layout : chain_tree.Layout

/-- Trait declaration: [table_vrf::merkle::Branch]
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
structure merkle.Branch (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  parent : Self → Self → Result Self

/-- [table_vrf::node::Lanes]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.Lanes := Array Std.U32 16#usize

/-- [table_vrf::chain_tree::PublicKey]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
structure chain_tree.PublicKey where
  root : node.Node Std.U32
  layout : chain_tree.Layout

/-- [table_vrf::types::Output]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Output := node.Node Std.U32

/-- [table_vrf::merkle::Path]
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[reducible]
def _root_.table_vrf.merkle.Path := alloc.vec.Vec (node.Node Std.U32)

/-- [table_vrf::chains::Opening]
    Source: 'designs/d-hash/rust/src/chains.rs' -/
structure chains.Opening where
  secret : node.Node Std.U32
  path : merkle.Path

/-- [table_vrf::chain_tree::Proof]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Proof := chains.Opening

/-- [table_vrf::error::Error]
    Source: 'designs/d-hash/rust/src/error.rs' -/
@[discriminant isize]
inductive error.Error where
| Length : Std.Usize → Std.Usize → error.Error
| SlotOutOfRange : error.Error
| InvalidProof : error.Error
| InvalidRate : error.Error
| InvalidTerms : Str → error.Error
| RateAboveCap : error.Error
| MissingBeacon : error.Error
| NotScheduled : error.Error
| LosingTicket : error.Error

/-- [table_vrf::sha256::Sha256]
    Source: 'designs/d-hash/rust/src/sha256/mod.rs' -/
structure sha256.Sha256 (W : Type) where
  state : Array W 8#usize
  block : Array W 16#usize
  words_absorbed : Std.U64

/-- [table_vrf::lottery::draw::Account]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
def _root_.table_vrf.lottery.draw.Account := Array Std.U8 32#usize

/-- [table_vrf::lottery::draw::Beacons]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
structure lottery.draw.Beacons where
  first_epoch : Std.U32
  values : Slice (Array Std.U8 32#usize)

/-- [table_vrf::lottery::fraction::Fraction]
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[reducible]
def _root_.table_vrf.lottery.fraction.Fraction := Array Std.U64 4#usize

/-- [table_vrf::lottery::fraction::Mask]
    Source: 'designs/d-hash/rust/src/lottery/fraction.rs' -/
@[reducible]
def _root_.table_vrf.lottery.fraction.Mask := Std.U64

/-- [table_vrf::lottery::gap::Gaps]
    Source: 'designs/d-hash/rust/src/lottery/gap.rs' -/
structure lottery.gap.Gaps where
  powers : alloc.vec.Vec lottery.fraction.Fraction

/-- [table_vrf::lottery::terms::Shape]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
structure lottery.terms.Shape where
  window_slots : Std.U32
  epoch_slots : Std.U32
  positions : Std.U32
  chains : Std.U32

/-- [table_vrf::lottery::terms::Rate]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
structure lottery.terms.Rate where
  numerator : Std.U32
  denominator : Std.U32

/-- [table_vrf::lottery::terms::Terms]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
structure lottery.terms.Terms where
  shape : lottery.terms.Shape
  cap : lottery.terms.Rate

/-- [table_vrf::lottery::lookahead::DrawId]
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
structure lottery.lookahead.DrawId where
  spent : Std.U32
  epoch : Std.U32

/-- [table_vrf::lottery::lookahead::Guess]
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[discriminant isize]
inductive lottery.lookahead.Guess where
| NextPositions : lottery.lookahead.Guess
| NextEpochs : lottery.lookahead.Guess

/-- [table_vrf::lottery::verifier::PublicKey]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
structure lottery.verifier.PublicKey where
  root : node.Node Std.U32
  terms : lottery.terms.Terms
  account : lottery.draw.Account

/-- [table_vrf::lottery::lookahead::Lookahead]
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
structure lottery.lookahead.Lookahead where
  guess : lottery.lookahead.Guess
  positions : sha256.Sha256 node.Lanes
  spent : Std.U32
  draws : node.Node node.Lanes
  first : lottery.lookahead.DrawId
  next_lane : Std.Usize

/-- [table_vrf::lottery::schedule::Schedule]
    Source: 'designs/d-hash/rust/src/lottery/schedule.rs' -/
structure lottery.schedule.Schedule where
  terms : lottery.terms.Terms
  window : Std.U32
  slot : Std.U32
  spent : Std.U32

/-- [table_vrf::lottery::owner::SecretKey]
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
structure lottery.owner.SecretKey where
  public_key : lottery.verifier.PublicKey
  chains : table_vrf.chains.Chains
  gaps : lottery.gap.Gaps
  schedule : lottery.schedule.Schedule
  draws : Option (table_vrf.chains.Position × (sha256.Sha256 Std.U32))

/-- [table_vrf::lottery::verifier::Ticket]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.Ticket := chains.Opening

/-- [table_vrf::lottery::owner::Candidate]
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
structure lottery.owner.Candidate where
  terms : lottery.terms.Terms
  slot : types.Slot
  output : types.Output
  ticket : lottery.verifier.Ticket

/-- [table_vrf::lottery::terms::Threshold]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
structure lottery.terms.Threshold where
  numerator : Std.U64
  denominator : Std.U64

/-- [table_vrf::table::PublicKey]
    Source: 'designs/d-hash/rust/src/table.rs' -/
structure table.PublicKey where
  salt : Array Std.U32 4#usize
  root : node.Node Std.U32

/-- [table_vrf::table::SecretKey]
    Source: 'designs/d-hash/rust/src/table.rs' -/
structure table.SecretKey where
  seed : types.Seed
  top : merkle.Tree (node.Node Std.U32)
  public_key : table.PublicKey

/-- [table_vrf::table::Subtree]
    Source: 'designs/d-hash/rust/src/table.rs' -/
structure table.Subtree where
  lower : merkle.Tree (node.Node node.Lanes)
  upper : merkle.Tree (node.Node Std.U32)

/-- [table_vrf::table::Proof]
    Source: 'designs/d-hash/rust/src/table.rs' -/
structure table.Proof where
  secret : Array Std.U32 4#usize
  path : merkle.Path

end table_vrf
