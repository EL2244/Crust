-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.VoleParams
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::scale]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale_loop.body
  (scalar : arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (a : Array arch.poly.Gf128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Gf128 10#usize)) (Array arch.poly.Gf128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let g ← Array.index_usize a i
    let g1 ← arch.poly.Gf128.mul g scalar
    let a1 ← Array.update a i g1
    ok (cont (iter1, a1))

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::scale]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array arch.poly.Gf128 10#usize)
  (scalar : arch.poly.Gf128) :
  Result (Array arch.poly.Gf128 10#usize)
  := do
  loop
    (fun (iter1, a1) =>
      vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale_loop.body
      scalar iter1 a1)
    (iter, a)

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::scale]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale
  (self : vole.ring.Polynomial) (scalar : arch.poly.Gf128) :
  Result vole.ring.Polynomial
  := do
  let i ← self.degree + 1#usize
  let a ←
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale_loop
      { start := 0#usize, «end» := i } self.coefficients scalar
  ok { self with coefficients := a }

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::times]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0_loop0.body
  (a : Array arch.poly.Gf128 10#usize) (a1 : Array arch.poly.Gf128 10#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coefficients : Array arch.poly.Gf128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Gf128 10#usize)) (Array arch.poly.Gf128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coefficients)
  | some j =>
    let g ← Array.index_usize a i
    let g1 ← Array.index_usize a1 j
    let product ← arch.poly.Gf128.mul g g1
    let i1 ← i + j
    let g2 ← Array.index_usize coefficients i1
    let g3 ← arch.poly.Gf128.add g2 product
    let i2 ← i + j
    let a2 ← Array.update coefficients i2 g3
    ok (cont (iter1, a2))

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::times]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array arch.poly.Gf128 10#usize)
  (a1 : Array arch.poly.Gf128 10#usize)
  (coefficients : Array arch.poly.Gf128 10#usize) (i : Std.Usize) :
  Result (Array arch.poly.Gf128 10#usize)
  := do
  loop
    (fun (iter1, coefficients1) =>
      vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0_loop0.body
      a a1 i iter1 coefficients1)
    (iter, coefficients)

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::times]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0.body
  (a : Array arch.poly.Gf128 10#usize) (other : vole.ring.Polynomial)
  (iter : core.ops.range.Range Std.Usize)
  (coefficients : Array arch.poly.Gf128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Gf128 10#usize)) (vole.ring.Polynomial × (Array arch.poly.Gf128
    10#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (other, coefficients))
  | some i =>
    let i1 ← other.degree + 1#usize
    let coefficients1 ←
      vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0_loop0
        { start := 0#usize, «end» := i1 } a other.coefficients coefficients i
    ok (cont (iter1, coefficients1))

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::times]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array arch.poly.Gf128 10#usize)
  (other : vole.ring.Polynomial)
  (coefficients : Array arch.poly.Gf128 10#usize) :
  Result (vole.ring.Polynomial × (Array arch.poly.Gf128 10#usize))
  := do
  loop
    (fun (iter1, coefficients1) =>
      vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0.body a
      other iter1 coefficients1)
    (iter, coefficients)

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::times]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times
  (self : vole.ring.Polynomial) (other : vole.ring.Polynomial) :
  Result vole.ring.Polynomial
  := do
  let g ← field.gf128.Gf128.zero
  let coefficients := Array.repeat 10#usize g
  let i ← self.degree + 1#usize
  let (other1, coefficients1) ←
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times_loop0
      { start := 0#usize, «end» := i } self.coefficients other coefficients
  let i1 ← self.degree + other1.degree
  ok { coefficients := coefficients1, degree := i1 }

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::plus]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus_loop.body
  (other : vole.ring.Polynomial) (iter : core.ops.range.Range Std.Usize)
  (self : vole.ring.Polynomial) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × vole.ring.Polynomial)
    (vole.ring.Polynomial × vole.ring.Polynomial))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, other))
  | some i =>
    let g ← Array.index_usize self.coefficients i
    let g1 ← Array.index_usize other.coefficients i
    let g2 ← arch.poly.Gf128.add g g1
    let a ← Array.update self.coefficients i g2
    ok (cont (iter1, { self with coefficients := a }))

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::plus]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus_loop
  (iter : core.ops.range.Range Std.Usize) (self : vole.ring.Polynomial)
  (other : vole.ring.Polynomial) :
  Result (vole.ring.Polynomial × vole.ring.Polynomial)
  := do
  loop
    (fun (iter1, self1) =>
      vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus_loop.body other
      iter1 self1)
    (iter, self)

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::plus]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus
  (self : vole.ring.Polynomial) (other : vole.ring.Polynomial) :
  Result vole.ring.Polynomial
  := do
  let i ← vole.params.DEGREE + 1#usize
  let (self1, other1) ←
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus_loop
      { start := 0#usize, «end» := i } self other
  if other1.degree > self1.degree
  then ok { self1 with degree := other1.degree }
  else ok self1

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}::constant]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.constant
  (value : arch.poly.Gf128) : Result vole.ring.Polynomial := do
  let g ← field.gf128.Gf128.zero
  let coefficients := Array.repeat 10#usize g
  let coefficients1 ← Array.update coefficients 0#usize value
  ok { coefficients := coefficients1, degree := 0#usize }

/-- [rotatable_vrf::vole::ring::{impl core::clone::Clone for rotatable_vrf::vole::ring::Polynomial}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.CoreCloneClone.clone
  (self : vole.ring.Polynomial) : Result vole.ring.Polynomial := do
  ok self

/-- Trait implementation: [rotatable_vrf::vole::ring::{impl core::clone::Clone for rotatable_vrf::vole::ring::Polynomial}]
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[reducible]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.CoreCloneClone : core.clone.Clone
  vole.ring.Polynomial := {
  clone := vole.ring.Polynomial.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rotatable_vrf::vole::ring::{impl core::marker::Copy for rotatable_vrf::vole::ring::Polynomial}]
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[reducible]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.CoreMarkerCopy : core.marker.Copy
  vole.ring.Polynomial := {
  cloneInst := vole.ring.Polynomial.Insts.CoreCloneClone
}

/-- Trait implementation: [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::vole::ring::Polynomial}]
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[reducible]
def _root_.rotatable_vrf.vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing : vole.ring.Ring
  vole.ring.Polynomial := {
  coremarkerCopyInst := vole.ring.Polynomial.Insts.CoreMarkerCopy
  constant := vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.constant
  plus := vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.plus
  times := vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.times
  scale := vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.scale
}

/-- [rotatable_vrf::vole::ring::{rotatable_vrf::vole::ring::Polynomial}::committed]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.vole.ring.Polynomial.committed
  (value : arch.poly.Gf128) (tag : arch.poly.Gf128) :
  Result vole.ring.Polynomial
  := do
  let line ←
    vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing.constant value
  let a ← Array.update line.coefficients 1#usize tag
  ok { coefficients := a, degree := 1#usize }

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::arch::poly::Gf128}::scale]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.scale
  (self : arch.poly.Gf128) (scalar : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  arch.poly.Gf128.mul self scalar

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::arch::poly::Gf128}::times]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.times
  (self : arch.poly.Gf128) (other : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  arch.poly.Gf128.mul self other

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::arch::poly::Gf128}::plus]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.plus
  (self : arch.poly.Gf128) (other : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  arch.poly.Gf128.add self other

/-- [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::arch::poly::Gf128}::constant]:
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.constant
  (value : arch.poly.Gf128) : Result arch.poly.Gf128 := do
  ok value

/-- Trait implementation: [rotatable_vrf::vole::ring::{impl rotatable_vrf::vole::ring::Ring for rotatable_vrf::arch::poly::Gf128}]
    Source: 'designs/d-sys-transparency/rust/src/vole/ring.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing : vole.ring.Ring
  arch.poly.Gf128 := {
  coremarkerCopyInst := arch.poly.Gf128.Insts.CoreMarkerCopy
  constant := arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.constant
  plus := arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.plus
  times := arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.times
  scale := arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing.scale
}

end rotatable_vrf
