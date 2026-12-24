-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.LeanMod
import VrfRust.AsconVrf.Funs.LeanTranscript
import VrfRust.AsconVrf.Funs.PrimitivesField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::degree_check::LAGRANGE_BASIS]
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.degree_check.LAGRANGE_BASIS
  : Array (Array Std.U128 9#usize) 9#usize :=
  Array.make 9#usize [
    Array.make 9#usize [
      1#u128, 250485631205690813382761863803940489025#u128,
      145765186983921236031666718856589171362#u128,
      41979584429516874239536888764819634496#u128,
      179573932972173074565176512031869152821#u128,
      41979584429516874239536888764819634496#u128,
      41979584429516874239536888764819634496#u128, 0#u128,
      97473907883238602641804731651575827094#u128
      ],
    Array.make 9#usize [
      93778605056951545048961505985132971695#u128,
      274775155699676934724933999833864343250#u128,
      49146703879316860191604302657613287302#u128,
      218446308634114473246186211597509671645#u128,
      241938751955814221004343368017298830646#u128,
      83959168859033748479073777529639268992#u128,
      41979584429516874239536888764819634496#u128,
      278136392979767235404733209337310298680#u128,
      105118259799249095307798107866356826600#u128
      ],
    Array.make 9#usize [
      176735802974440907380202315487817598135#u128,
      269768407693059773771522292508697971348#u128,
      78994120892360714732569105296660477638#u128,
      67673886269030042138854777009455334443#u128,
      225425112237773055464678797908643368054#u128,
      43516879615850784269835406527331896256#u128,
      41979584429516874239536888764819634496#u128,
      210236519598498190615596215732713653200#u128,
      105118259799249095307798107866356826600#u128
      ],
    Array.make 9#usize [
      140667907585427317573442258977699457510#u128,
      32478501106310502568936432976772450403#u128,
      31410680023471242781234579147547834908#u128,
      140967631482651136739476665535235449058#u128,
      162501285768318097005024172484377746378#u128,
      167918337718067496958147555059278537984#u128,
      41979584429516874239536888764819634496#u128,
      279734290439181115144552651965477524399#u128,
      263050985848148499642879732795766288222#u128
      ],
    Array.make 9#usize [
      295438954225931069053472527382620462638#u128,
      146263267600393003573798078516331130431#u128,
      10911679684079543829922925064318452572#u128,
      150923992187261485335827333055760754536#u128,
      135354796907367283991207393292828566154#u128,
      129968959587858440906150023671855914048#u128,
      41979584429516874239536888764819634496#u128,
      31356842629778608181395108887760518385#u128,
      263050985848148499642879732795766288222#u128
      ],
    Array.make 9#usize [
      136112946768375385385349842972707284564#u128,
      238808121915896587032723417138928862505#u128,
      133207008444566175111875393600601111719#u128,
      36683359554668033021686535519571866958#u128,
      67687904584028222699507311295152797507#u128,
      87033759231701568539670813054663792512#u128,
      41979584429516874239536888764819634496#u128,
      202775983669345415444332705723110472623#u128,
      126188564770450423727412280239605090488#u128
      ],
    Array.make 9#usize [
      151236607520417094872610936636341427272#u128,
      182688836062437902789799529777470674766#u128,
      164337612460078561696416788535436264935#u128,
      158978657257713107544247044288254979277#u128,
      60442515310902499935310759007811587587#u128,
      126188044399848013534334750255947378368#u128,
      41979584429516874239536888764819634496#u128,
      263697032039754464090959563904738538263#u128,
      126188564770450423727412280239605090488#u128
      ],
    Array.make 9#usize [
      63638078309826670008169863599158202359#u128,
      279060441133845981242657951312225776685#u128,
      49613264612015947103844319174535097055#u128,
      115939957185286662137750888763746760979#u128,
      135764587647570969726926828288719670986#u128, 0#u128, 0#u128,
      158279261973642087809163185926001347140#u128,
      209078513123170327578898054235024927896#u128
      ],
    Array.make 9#usize [
      321482786887880609155567422367176214394#u128,
      325174016335402065921342044360898977522#u128,
      49613264612015947103844319174535097055#u128,
      65269600417752367425290804014452733913#u128,
      135764587647570969726926828288719670986#u128, 0#u128, 0#u128,
      311498637301608766777686004153126577884#u128,
      209078513123170327578898054235024927896#u128
      ]
    ]

/-- [ascon_vrf::lean::degree_check::node]:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
def _root_.ascon_vrf.lean.degree_check.node
  (i : Std.Usize) : Result primitives.field.Gf128 := do
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← i1 + 1#u128
  primitives.field.Gf128.new i2

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop0_loop0.body
  (witness : ascon.statement.WitnessBits)
  (witness_intercepts : Slice primitives.field.Gf128) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (point : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some k =>
    let b ← ascon.statement.WitnessBits.bit witness k
    let g ← primitives.field.Gf128.Insts.CoreConvertFromBool.from b
    let g1 ← Slice.index_usize witness_intercepts k
    let g2 ← lean.degree_check.node i
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 g2
    let g4 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g3
    let point1 ← alloc.vec.Vec.push point g4
    ok (cont (iter1, point1))

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (witness : ascon.statement.WitnessBits)
  (witness_intercepts : Slice primitives.field.Gf128) (i : Std.Usize)
  (point : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, point1) => lean.degree_check.Polynomial.prove_loop0_loop0.body
      witness witness_intercepts i iter1 point1)
    (iter, point)

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop body 2:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop0_loop1.body
  (i : Std.Usize) (value : primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (all : Array primitives.field.Gf128 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 9#usize)) (Array primitives.field.Gf128 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let (g, index_mut_back) ← Array.index_mut_usize all j
    let a ← Array.index_usize lean.degree_check.LAGRANGE_BASIS i
    let i1 ← Array.index_usize a j
    let g1 ← primitives.field.Gf128.new i1
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul value g1
    let g3 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g2
    let a1 := index_mut_back g3
    ok (cont (iter1, a1))

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop 2:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (all : Array primitives.field.Gf128 9#usize) (i : Std.Usize)
  (value : primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 9#usize)
  := do
  loop
    (fun (iter1, all1) => lean.degree_check.Polynomial.prove_loop0_loop1.body i
      value iter1 all1)
    (iter, all)

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop0.body
  (constraints : ascon.constraints.RoundConstraints)
  (witness : ascon.statement.WitnessBits)
  (witness_intercepts : Slice primitives.field.Gf128)
  (weights : alloc.vec.Vec primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (all : Array primitives.field.Gf128 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 9#usize)) (Array primitives.field.Gf128 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let point :=
      alloc.vec.Vec.with_capacity primitives.field.Gf128
        ascon.statement.WitnessBits.LEN
    let point1 ←
      lean.degree_check.Polynomial.prove_loop0_loop0
        { start := 0#usize, «end» := ascon.statement.WitnessBits.LEN } witness
        witness_intercepts i point
    let s := alloc.vec.Vec.deref weights
    let s1 := alloc.vec.Vec.deref point1
    let value ← ascon.constraints.RoundConstraints.evaluate constraints s s1
    let all1 ←
      lean.degree_check.Polynomial.prove_loop0_loop1
        { start := 0#usize, «end» := ascon.constraints.DEGREE } all i value
    ok (cont (iter1, all1))

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop0
  (iter : core.ops.range.Range Std.Usize)
  (constraints : ascon.constraints.RoundConstraints)
  (witness : ascon.statement.WitnessBits)
  (witness_intercepts : Slice primitives.field.Gf128)
  (weights : alloc.vec.Vec primitives.field.Gf128)
  (all : Array primitives.field.Gf128 9#usize) :
  Result (Array primitives.field.Gf128 9#usize)
  := do
  loop
    (fun (iter1, all1) => lean.degree_check.Polynomial.prove_loop0.body
      constraints witness witness_intercepts weights iter1 all1)
    (iter, all)

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop body 3:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop1.body
  (masks : Array primitives.field.Gf128 12#usize)
  (mask_intercepts : Array primitives.field.Gf128 12#usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : Array primitives.field.Gf128 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 9#usize)) (Array primitives.field.Gf128 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let (g, index_mut_back) ← Array.index_mut_usize all m
    let g1 ← Array.index_usize masks m
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g1
    let i ← m + 1#usize
    let all1 := index_mut_back g2
    let (g3, index_mut_back1) ← Array.index_mut_usize all1 i
    let g4 ← Array.index_usize mask_intercepts m
    let g5 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g3 g4
    let a := index_mut_back1 g5
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]: loop 3:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove_loop1
  (iter : core.ops.range.Range Std.Usize)
  (masks : Array primitives.field.Gf128 12#usize)
  (mask_intercepts : Array primitives.field.Gf128 12#usize)
  (all : Array primitives.field.Gf128 9#usize) :
  Result (Array primitives.field.Gf128 9#usize)
  := do
  loop
    (fun (iter1, all1) => lean.degree_check.Polynomial.prove_loop1.body masks
      mask_intercepts iter1 all1)
    (iter, all)

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::prove]:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
def _root_.ascon_vrf.lean.degree_check.Polynomial.prove
  (transcript : lean.transcript.Transcript)
  (constraints : ascon.constraints.RoundConstraints)
  (witness : ascon.statement.WitnessBits)
  (witness_intercepts : Slice primitives.field.Gf128)
  (masks : Array primitives.field.Gf128 12#usize)
  (mask_intercepts : Array primitives.field.Gf128 12#usize) :
  Result lean.degree_check.Polynomial
  := do
  let i ← ascon.constraints.RoundConstraints.COUNT
  let weights ← lean.transcript.Transcript.weights transcript i
  let g ← primitives.field.Gf128.ZERO
  let all := Array.repeat 9#usize g
  let all1 ←
    lean.degree_check.Polynomial.prove_loop0
      { start := 0#usize, «end» := ascon.constraints.DEGREE } constraints
      witness witness_intercepts weights all
  let i1 ← lean.DEGREE_MASKS
  let all2 ←
    lean.degree_check.Polynomial.prove_loop1 { start := 0#usize, «end» := i1 }
      masks mask_intercepts all1
  let g1 ← primitives.field.Gf128.ZERO
  let coefficients := Array.repeat 8#usize g1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut coefficients)
  let i2 ← ascon.constraints.DEGREE - 1#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice primitives.field.Gf128))
      all2 { «end» := i2 }
  let s2 ←
    core.slice.Slice.copy_from_slice
      primitives.field.Gf128.Insts.CoreMarkerCopy s s1
  let coefficients1 := to_slice_mut_back s2
  let i3 ← ascon.constraints.DEGREE - 1#usize
  let g2 ← Array.index_usize all2 i3
  ok { coefficients := coefficients1, constant := g2 }

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::recover]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.degree_check.Polynomial.recover_loop0.body
  (witness_tags : Slice primitives.field.Gf128) (t : primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (point : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some k =>
    let g ← Slice.index_usize witness_tags k
    let g1 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g t
    let point1 ← alloc.vec.Vec.push point g1
    ok (cont (iter1, point1))

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::recover]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.degree_check.Polynomial.recover_loop0
  (iter : core.ops.range.Range Std.Usize)
  (witness_tags : Slice primitives.field.Gf128) (t : primitives.field.Gf128)
  (point : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, point1) => lean.degree_check.Polynomial.recover_loop0.body
      witness_tags t iter1 point1)
    (iter, point)

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::recover]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.degree_check.Polynomial.recover_loop1.body
  (coefficients : Array primitives.field.Gf128 8#usize)
  (mask_tags : Array primitives.field.Gf128 12#usize)
  (delta : primitives.field.Gf128) (iter : core.ops.range.Range Std.Usize)
  (constant : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constant)
  | some m =>
    let g ← Array.index_usize coefficients m
    let g1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add constant g
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 delta
    let g3 ← Array.index_usize mask_tags m
    let constant1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g2 g3
    ok (cont (iter1, constant1))

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::recover]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.degree_check.Polynomial.recover_loop1
  (iter : core.ops.range.Range Std.Usize)
  (coefficients : Array primitives.field.Gf128 8#usize)
  (mask_tags : Array primitives.field.Gf128 12#usize)
  (delta : primitives.field.Gf128) (constant : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, constant1) => lean.degree_check.Polynomial.recover_loop1.body
      coefficients mask_tags delta iter1 constant1)
    (iter, constant)

/-- [ascon_vrf::lean::degree_check::{ascon_vrf::lean::degree_check::Polynomial}::recover]:
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
def _root_.ascon_vrf.lean.degree_check.Polynomial.recover
  (transcript : lean.transcript.Transcript)
  (constraints : ascon.constraints.RoundConstraints)
  (coefficients : Array primitives.field.Gf128 8#usize)
  (witness_tags : Slice primitives.field.Gf128)
  (mask_tags : Array primitives.field.Gf128 12#usize)
  (delta : primitives.field.Gf128) :
  Result lean.degree_check.Polynomial
  := do
  let i ← ascon.constraints.RoundConstraints.COUNT
  let weights ← lean.transcript.Transcript.weights transcript i
  let t ← primitives.field.Gf128.invert delta
  let point :=
    alloc.vec.Vec.with_capacity primitives.field.Gf128
      ascon.statement.WitnessBits.LEN
  let point1 ←
    lean.degree_check.Polynomial.recover_loop0
      { start := 0#usize, «end» := ascon.statement.WitnessBits.LEN }
      witness_tags t point
  let s := alloc.vec.Vec.deref weights
  let s1 := alloc.vec.Vec.deref point1
  let g ← ascon.constraints.RoundConstraints.evaluate constraints s s1
  let constant ←
    primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g delta
  let i1 ← lean.DEGREE_MASKS
  let constant1 ←
    lean.degree_check.Polynomial.recover_loop1
      { start := 0#usize, «end» := i1 } coefficients mask_tags delta constant
  ok { coefficients, constant := constant1 }

end ascon_vrf
