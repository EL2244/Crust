-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import VrfRust.TableVrf.Funs.LotteryDraw
import VrfRust.TableVrf.Funs.LotteryFraction
import VrfRust.TableVrf.Funs.LotterySchedule
import VrfRust.TableVrf.Funs.LotteryTerms
import VrfRust.TableVrf.Funs.Node
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::lottery::lookahead::{impl core::clone::Clone for table_vrf::lottery::lookahead::DrawId}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
def _root_.table_vrf.lottery.lookahead.DrawId.Insts.CoreCloneClone.clone
  (self : lottery.lookahead.DrawId) : Result lottery.lookahead.DrawId := do
  ok self

/-- Trait implementation: [table_vrf::lottery::lookahead::{impl core::clone::Clone for table_vrf::lottery::lookahead::DrawId}]
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[reducible]
def _root_.table_vrf.lottery.lookahead.DrawId.Insts.CoreCloneClone : core.clone.Clone
  lottery.lookahead.DrawId := {
  clone := lottery.lookahead.DrawId.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::lookahead::{impl core::marker::Copy for table_vrf::lottery::lookahead::DrawId}]
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[reducible]
def _root_.table_vrf.lottery.lookahead.DrawId.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.lookahead.DrawId := {
  cloneInst := lottery.lookahead.DrawId.Insts.CoreCloneClone
}

/-- [table_vrf::lottery::lookahead::{impl core::clone::Clone for table_vrf::lottery::lookahead::Guess}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
def _root_.table_vrf.lottery.lookahead.Guess.Insts.CoreCloneClone.clone
  (self : lottery.lookahead.Guess) : Result lottery.lookahead.Guess := do
  ok self

/-- Trait implementation: [table_vrf::lottery::lookahead::{impl core::clone::Clone for table_vrf::lottery::lookahead::Guess}]
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[reducible]
def _root_.table_vrf.lottery.lookahead.Guess.Insts.CoreCloneClone : core.clone.Clone
  lottery.lookahead.Guess := {
  clone := lottery.lookahead.Guess.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::lookahead::{impl core::marker::Copy for table_vrf::lottery::lookahead::Guess}]
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[reducible]
def _root_.table_vrf.lottery.lookahead.Guess.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.lookahead.Guess := {
  cloneInst := lottery.lookahead.Guess.Insts.CoreCloneClone
}

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Guess}::lane]:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
def _root_.table_vrf.lottery.lookahead.Guess.lane
  (self : lottery.lookahead.Guess) (first : lottery.lookahead.DrawId)
  (lane : Std.Usize) :
  Result lottery.lookahead.DrawId
  := do
  match self with
  | lottery.lookahead.Guess.NextPositions =>
    let i ← lift (UScalar.cast .U32 lane)
    let i1 ← first.spent + i
    ok { first with spent := i1 }
  | lottery.lookahead.Guess.NextEpochs =>
    let i ← lift (UScalar.cast .U32 lane)
    let i1 ← first.epoch + i
    ok { first with epoch := i1 }

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Guess}::positions]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.lookahead.Guess.positions_loop.body
  (self : lottery.lookahead.Guess) (secrets : Slice (node.Node Std.U32))
  (spent : Std.U32) (position : chains.Position)
  (iter : core.ops.range.Range Std.Usize) (steps : Array Std.U32 16#usize)
  (gathered : node.Node node.Lanes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize) × (node.Node node.Lanes)) (chains.Position × (Array Std.U32
    16#usize) × (node.Node node.Lanes)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (position, steps, gathered))
  | some lane =>
    let id ← lottery.lookahead.Guess.lane self { spent, epoch := 0#u32 } lane
    let i ← id.spent - spent
    let i1 ← position.step + i
    let (_, index_mut_back) ← Array.index_mut_usize steps lane
    let i2 ← lift (UScalar.cast .Usize id.spent)
    let i3 := Slice.len secrets
    if i2 < i3
    then
      let i4 ← lift (UScalar.cast .Usize id.spent)
      let n ← Slice.index_usize secrets i4
      let gathered1 ← node.NodeLanes.set_lane gathered lane n
      let a := index_mut_back i1
      ok (cont (iter1, a, gathered1))
    else let a := index_mut_back i1
         ok (cont (iter1, a, gathered))

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Guess}::positions]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.lookahead.Guess.positions_loop
  (iter : core.ops.range.Range Std.Usize) (self : lottery.lookahead.Guess)
  (secrets : Slice (node.Node Std.U32)) (spent : Std.U32)
  (position : chains.Position) (steps : Array Std.U32 16#usize)
  (gathered : node.Node node.Lanes) :
  Result (chains.Position × (Array Std.U32 16#usize) × (node.Node node.Lanes))
  := do
  loop
    (fun (iter1, steps1, gathered1) =>
      lottery.lookahead.Guess.positions_loop.body self secrets spent position
      iter1 steps1 gathered1)
    (iter, steps, gathered)

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Guess}::positions]:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
def _root_.table_vrf.lottery.lookahead.Guess.positions
  (self : lottery.lookahead.Guess) (key : lottery.verifier.PublicKey)
  (secrets : Slice (node.Node Std.U32)) (spent : Std.U32)
  (position : chains.Position) :
  Result (sha256.Sha256 node.Lanes)
  := do
  let steps := Array.repeat 16#usize 0#u32
  let (position1, steps1, gathered) ←
    lottery.lookahead.Guess.positions_loop
      { start := 0#usize, «end» := node.LANES } self secrets spent position
      steps node.NodeLanes.ZERO
  let account ← lottery.draw.Account.node key.account
  hash.draws_lanes key.root account position1.chain steps1 gathered

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Lookahead}::new]:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
def _root_.table_vrf.lottery.lookahead.Lookahead.new
  (key : lottery.verifier.PublicKey) (secrets : Slice (node.Node Std.U32))
  (schedule : lottery.schedule.Schedule) :
  Result lottery.lookahead.Lookahead
  := do
  let b ← lottery.terms.Terms.has_long_epochs key.terms
  let guess ←
    if b
    then ok lottery.lookahead.Guess.NextPositions
    else ok lottery.lookahead.Guess.NextEpochs
  let p ← lottery.schedule.Schedule.position schedule
  let s ← lottery.lookahead.Guess.positions guess key secrets 0#u32 p
  ok
    {
      guess,
      positions := s,
      spent := 0#u32,
      draws := node.NodeLanes.ZERO,
      first := { spent := 0#u32, epoch := 0#u32 },
      next_lane := node.LANES
    }

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Lookahead}::draw_batch]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.lookahead.Lookahead.draw_batch_loop.body
  (self : lottery.lookahead.Lookahead) (i : Std.U32)
  (s : Slice (Array Std.U8 32#usize)) (first : lottery.lookahead.DrawId)
  (iter : core.ops.range.Range Std.Usize) (epochs : Array Std.U32 16#usize)
  (gathered : node.Node node.Lanes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize) × (node.Node node.Lanes)) (lottery.lookahead.Lookahead × (Array
    Std.U32 16#usize) × (node.Node node.Lanes)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, epochs, gathered))
  | some lane =>
    let di ← lottery.lookahead.Guess.lane self.guess first lane
    let (_, index_mut_back) ← Array.index_mut_usize epochs lane
    let r ← lottery.draw.Beacons.get { first_epoch := i, values := s } di.epoch
    match r with
    | core.result.Result.Ok beacon =>
      let gathered1 ← node.NodeLanes.set_lane gathered lane beacon
      let a := index_mut_back di.epoch
      ok (cont (iter1, a, gathered1))
    | core.result.Result.Err _ =>
      let a := index_mut_back di.epoch
      ok (cont (iter1, a, gathered))

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Lookahead}::draw_batch]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.lookahead.Lookahead.draw_batch_loop
  (iter : core.ops.range.Range Std.Usize) (self : lottery.lookahead.Lookahead)
  (i : Std.U32) (s : Slice (Array Std.U8 32#usize))
  (first : lottery.lookahead.DrawId) (epochs : Array Std.U32 16#usize)
  (gathered : node.Node node.Lanes) :
  Result (lottery.lookahead.Lookahead × (Array Std.U32 16#usize) × (node.Node
    node.Lanes))
  := do
  loop
    (fun (iter1, epochs1, gathered1) =>
      lottery.lookahead.Lookahead.draw_batch_loop.body self i s first iter1
      epochs1 gathered1)
    (iter, epochs, gathered)

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Lookahead}::draw_batch]:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
def _root_.table_vrf.lottery.lookahead.Lookahead.draw_batch
  (self : lottery.lookahead.Lookahead) (beacons : lottery.draw.Beacons)
  (first : lottery.lookahead.DrawId) :
  Result (node.Node node.Lanes)
  := do
  let epochs := Array.repeat 16#usize 0#u32
  let (self1, epochs1, gathered) ←
    lottery.lookahead.Lookahead.draw_batch_loop
      { start := 0#usize, «end» := node.LANES } self beacons.first_epoch
      beacons.values first epochs node.NodeLanes.ZERO
  hash.gap_draw_lanes self1.positions epochs1 gathered

/-- [table_vrf::lottery::lookahead::{table_vrf::lottery::lookahead::Lookahead}::next_draw]:
    Source: 'designs/d-hash/rust/src/lottery/lookahead.rs' -/
def _root_.table_vrf.lottery.lookahead.Lookahead.next_draw
  (self : lottery.lookahead.Lookahead) (key : lottery.verifier.PublicKey)
  (secrets : Slice (node.Node Std.U32)) (beacons : lottery.draw.Beacons)
  (schedule : lottery.schedule.Schedule) :
  Result ((core.result.Result lottery.fraction.Fraction error.Error) ×
    lottery.lookahead.Lookahead)
  := do
  let i ← lottery.schedule.Schedule.impl.spent schedule
  let i1 ← lottery.schedule.Schedule.epoch schedule
  let r ← lottery.draw.Beacons.get beacons i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if self.next_lane < node.LANES
    then
      let ready ←
        lottery.lookahead.Guess.lane self.guess self.first self.next_lane
      if ready.spent = i
      then
        if ready.epoch = i1
        then
          let draw ← node.NodeLanes.lane self.draws self.next_lane
          let i2 ← self.next_lane + 1#usize
          let f ← lottery.fraction.Fraction.from_node draw
          ok (core.result.Result.Ok f, { self with next_lane := i2 })
        else
          let (s, i2) ←
            if self.spent != i
            then
              do
              let position ← lottery.schedule.Schedule.position schedule
              let s1 ←
                lottery.lookahead.Guess.positions self.guess key secrets i
                  position
              ok (s1, i)
            else ok (self.positions, self.spent)
          let n ←
            lottery.lookahead.Lookahead.draw_batch
              { self with positions := s, spent := i2 } beacons
              { spent := i, epoch := i1 }
          let n1 ← node.NodeLanes.lane n 0#usize
          let f ← lottery.fraction.Fraction.from_node n1
          ok (core.result.Result.Ok f,
            {
              self
                with
                positions := s,
                spent := i2,
                draws := n,
                first := { spent := i, epoch := i1 },
                next_lane := 1#usize
            })
      else
        let (s, i2) ←
          if self.spent != i
          then
            do
            let position ← lottery.schedule.Schedule.position schedule
            let s1 ←
              lottery.lookahead.Guess.positions self.guess key secrets i
                position
            ok (s1, i)
          else ok (self.positions, self.spent)
        let n ←
          lottery.lookahead.Lookahead.draw_batch
            { self with positions := s, spent := i2 } beacons
            { spent := i, epoch := i1 }
        let n1 ← node.NodeLanes.lane n 0#usize
        let f ← lottery.fraction.Fraction.from_node n1
        ok (core.result.Result.Ok f,
          {
            self
              with
              positions := s,
              spent := i2,
              draws := n,
              first := { spent := i, epoch := i1 },
              next_lane := 1#usize
          })
    else
      let (s, i2) ←
        if self.spent != i
        then
          do
          let position ← lottery.schedule.Schedule.position schedule
          let s1 ←
            lottery.lookahead.Guess.positions self.guess key secrets i position
          ok (s1, i)
        else ok (self.positions, self.spent)
      let n ←
        lottery.lookahead.Lookahead.draw_batch
          { self with positions := s, spent := i2 } beacons
          { spent := i, epoch := i1 }
      let n1 ← node.NodeLanes.lane n 0#usize
      let f ← lottery.fraction.Fraction.from_node n1
      ok (core.result.Result.Ok f,
        {
          self
            with
            positions := s,
            spent := i2,
            draws := n,
            first := { spent := i, epoch := i1 },
            next_lane := 1#usize
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        lottery.fraction.Fraction (core.convert.FromSame error.Error) residual
    ok (r1, self)

end table_vrf
