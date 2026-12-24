-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import VrfRust.TableVrf.Funs.Chains
import VrfRust.TableVrf.Funs.LotteryDraw
import VrfRust.TableVrf.Funs.LotteryFraction
import VrfRust.TableVrf.Funs.LotteryGap
import VrfRust.TableVrf.Funs.LotterySchedule
import VrfRust.TableVrf.Funs.LotteryTerms
import VrfRust.TableVrf.Funs.LotteryVerifier
import VrfRust.TableVrf.Funs.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::SecretKey}::generate]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.SecretKey.generate
  (seed : types.Seed) (terms : lottery.terms.Terms)
  (account : lottery.draw.Account) :
  Result lottery.owner.SecretKey
  := do
  let s ← lottery.terms.Terms.impl.shape terms
  let i ← lottery.terms.Terms.chain_length terms
  let chains1 ← chains.Chains.generate seed s.chains i
  let n ← chains.Chains.root chains1
  let g ← lottery.gap.Gaps.new terms
  let s1 ← lottery.schedule.Schedule.at_window terms 0#u32
  ok
    {
      public_key := { root := n, terms, account },
      chains := chains1,
      gaps := g,
      schedule := s1,
      draws := none
    }

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::SecretKey}::public_key]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.SecretKey.impl.public_key
  (self : lottery.owner.SecretKey) : Result lottery.verifier.PublicKey := do
  ok self.public_key

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::SecretKey}::seek_window]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.SecretKey.seek_window
  (self : lottery.owner.SecretKey) (slot : types.Slot) :
  Result lottery.owner.SecretKey
  := do
  let i ← lottery.terms.Terms.window_of self.public_key.terms slot
  let s ← lottery.schedule.Schedule.at_window self.public_key.terms i
  ok { self with schedule := s }

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::SecretKey}::draws]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.SecretKey.impl.draws
  (self : lottery.owner.SecretKey) (position : chains.Position) :
  Result ((sha256.Sha256 Std.U32) × lottery.owner.SecretKey)
  := do
  match self.draws with
  | none =>
    let (secret, c) ← chains.Chains.cached_secret self.chains position
    let account ← lottery.draw.Account.node self.public_key.account
    let draws ←
      hash.draws self.public_key.root account position.chain position.step
        secret
    ok (draws, { self with chains := c, draws := (some (position, draws)) })
  | some p =>
    let (cached, draws) := p
    let b ← chains.Position.Insts.CoreCmpPartialEqPosition.eq cached position
    if b
    then ok (draws, self)
    else
      let (secret, c) ← chains.Chains.cached_secret self.chains position
      let account ← lottery.draw.Account.node self.public_key.account
      let draws1 ←
        hash.draws self.public_key.root account position.chain position.step
          secret
      ok (draws1,
        { self with chains := c, draws := (some (position, draws1)) })

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::SecretKey}::next_candidate]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.owner.SecretKey.next_candidate_loop.body
  (i : Std.U32) (s : Slice (Array Std.U8 32#usize))
  (self : lottery.owner.SecretKey) :
  Result (ControlFlow lottery.owner.SecretKey ((core.result.Result (Option
    lottery.owner.Candidate) error.Error) × lottery.verifier.PublicKey ×
    chains.Chains × lottery.gap.Gaps × lottery.schedule.Schedule × (Option
    (chains.Position × (sha256.Sha256 Std.U32)))))
  := do
  let i1 ← lottery.schedule.Schedule.impl.slot self.schedule
  let i2 ← types.SLOTS
  if i1 < i2
  then
    let i3 ← lottery.schedule.Schedule.epoch self.schedule
    let b ←
      lottery.draw.Beacons.end_before { first_epoch := i, values := s } i3
    if b
    then
      ok (done (core.result.Result.Ok none, self.public_key, self.chains,
        self.gaps, self.schedule, self.draws))
    else
      let position ← lottery.schedule.Schedule.position self.schedule
      let epoch ← lottery.schedule.Schedule.epoch self.schedule
      let r ← lottery.draw.Beacons.get { first_epoch := i, values := s } epoch
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (draws, self1) ← lottery.owner.SecretKey.impl.draws self position
        let n ← hash.gap_draw draws epoch val
        let u ← lottery.fraction.Fraction.from_node n
        let i4 ← lottery.gap.Gaps.gap self1.gaps u
        let (o, s1) ← lottery.schedule.Schedule.advance self1.schedule i4
        match o with
        | none => ok (cont { self1 with schedule := s1 })
        | some slot =>
          let (secret, c) ← chains.Chains.cached_secret self1.chains position
          let n1 ← hash.value_draw draws epoch val
          let o1 ← chains.Chains.open c position.chain secret
          ok (done (core.result.Result.Ok (some
            { terms := self1.public_key.terms, slot, output := n1, ticket := o1
            }), self1.public_key, c, self1.gaps, s1, self1.draws))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option lottery.owner.Candidate) (core.convert.FromSame
            error.Error) residual
        ok (done (r1, self.public_key, self.chains, self.gaps, self.schedule,
          self.draws))
  else
    ok (done (core.result.Result.Ok none, self.public_key, self.chains,
      self.gaps, self.schedule, self.draws))

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::SecretKey}::next_candidate]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.owner.SecretKey.next_candidate_loop
  (self : lottery.owner.SecretKey) (i : Std.U32)
  (s : Slice (Array Std.U8 32#usize)) :
  Result ((core.result.Result (Option lottery.owner.Candidate) error.Error) ×
    lottery.verifier.PublicKey × chains.Chains × lottery.gap.Gaps ×
    lottery.schedule.Schedule × (Option (chains.Position × (sha256.Sha256
    Std.U32))))
  := do
  loop
    (fun self1 => lottery.owner.SecretKey.next_candidate_loop.body i s self1)
    self

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::SecretKey}::next_candidate]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.SecretKey.next_candidate
  (self : lottery.owner.SecretKey) (beacons : lottery.draw.Beacons) :
  Result ((core.result.Result (Option lottery.owner.Candidate) error.Error) ×
    lottery.owner.SecretKey)
  := do
  let (r, pk, c, g, s, o) ←
    lottery.owner.SecretKey.next_candidate_loop self beacons.first_epoch
      beacons.values
  ok (r,
    { public_key := pk, chains := c, gaps := g, schedule := s, draws := o })

/-- [table_vrf::lottery::owner::{impl core::clone::Clone for table_vrf::lottery::owner::Candidate}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.Candidate.Insts.CoreCloneClone.clone
  (self : lottery.owner.Candidate) : Result lottery.owner.Candidate := do
  let t ← lottery.terms.Terms.Insts.CoreCloneClone.clone self.terms
  let s ← types.Slot.Insts.CoreCloneClone.clone self.slot
  let o ← types.Output.Insts.CoreCloneClone.clone self.output
  let t1 ← lottery.verifier.Ticket.Insts.CoreCloneClone.clone self.ticket
  ok { terms := t, slot := s, output := o, ticket := t1 }

/-- Trait implementation: [table_vrf::lottery::owner::{impl core::clone::Clone for table_vrf::lottery::owner::Candidate}]
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
@[reducible]
def _root_.table_vrf.lottery.owner.Candidate.Insts.CoreCloneClone : core.clone.Clone
  lottery.owner.Candidate := {
  clone := lottery.owner.Candidate.Insts.CoreCloneClone.clone
}

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::Candidate}::slot]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.Candidate.impl.slot
  (self : lottery.owner.Candidate) : Result types.Slot := do
  ok self.slot

/-- [table_vrf::lottery::owner::{table_vrf::lottery::owner::Candidate}::claim]:
    Source: 'designs/d-hash/rust/src/lottery/owner.rs' -/
def _root_.table_vrf.lottery.owner.Candidate.claim
  (self : lottery.owner.Candidate) (rate : lottery.terms.Rate) :
  Result (core.result.Result (Option (types.Output × lottery.verifier.Ticket))
    error.Error)
  := do
  let r ← lottery.terms.Terms.threshold self.terms rate
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← lottery.terms.Threshold.admits val self.output
    if b
    then
      let t ← lottery.verifier.Ticket.Insts.CoreCloneClone.clone self.ticket
      ok (core.result.Result.Ok (some (self.output, t)))
    else ok (core.result.Result.Ok none)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option (types.Output × lottery.verifier.Ticket)) (core.convert.FromSame
      error.Error) residual

end table_vrf
