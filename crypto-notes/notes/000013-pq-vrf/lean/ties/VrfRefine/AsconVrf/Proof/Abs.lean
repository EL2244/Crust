import VrfRefine.AsconVrf.Statement
import VrfRefine.Primitives.Steps
import Rust.Std.Spec
import Vrf.Vole.Proof.Val
/-! # How the crate's values are read -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high aesFrame)
open VrfRefine.Primitives (el)
open Gadget Shape

instance : Inhabited lean.vole.Share := ⟨⟨default, default⟩⟩
abbrev PP (s : Size) := P s (Slice U8)
variable {s : Size} (H : Tables s)
/-- The tables of the proof's typed points. -/
def tab : (z : Cipher.Z (PP s)) → Cipher.V (PP s) z := fun z => val H (layer s text (.inl (.inr z)))
/-- Block x of AES-256 in counter mode under k. -/
def ctr (k : Dg) (x : ℕ) : Blk := aes256 H k (num x)
/-- The statement that the model's verifier builds. -/
def stmt (k : Array U8 56#usize) (x : Slice U8) (y : Block) : St (Slice U8) :=
  val H (((aesFrame (Slice U8) (PP s)).stmt (keyAt (bytes k.val)) x y).via fun z => layer s text (.inl z))
def value (a : Array U8 40#usize) : Block := blockAt (bitAt (bytes a.val))
abbrev stmtOf (t : ascon.statement.Statement) := stmt H t.commitment t.input (value t.value)

/-- The number of challenge bits before tree i. -/
def Size.start (s : Size) (i : Fin s.τ) : ℕ := Crt.pos (n := s.G.n) ⟨i, 0⟩
variable (s) in
def ShapeIs (t : lean.params.TreeShape) (i : Fin s.τ) : Prop :=
  t.index.val = i ∧ t.depth.val = s.G.n i + 1 ∧ t.first_bit.val = Size.start s i
variable (s) in
def ChalIs (c : U128) (x : s.G.Chal) : Prop := c.val < 2 ^ s.b ∧ ∀ q, x q = bit c.val (chalAt s q)
def Els {n : ℕ} (l : List U128) (f : Fin n → Gf 128) : Prop := l.length = n ∧ ∀ i, el l[i.val]! = f i
def WitIs (w : Array U128 7#usize) (x : Bits Wit) : Prop := ∀ n < 896, bit w.val[n / 128]!.val (n % 128) = wire x n
def PointIs (l : List U128) (x : Wit → Gf 128) : Prop := l.length = 840 ∧ ∀ k, el l[k.num]! = x k
variable (s)
def MasksIs (a : Array U128 12#usize) (y : (PP s).S.Mask → Gf 128) : Prop := ∀ m, el a.val[mno _ m]! = y m
def TagsIs (l : List U128) (a : Array U128 12#usize) (q : (PP s).S.Tags) : Prop :=
  PointIs l (q.1 ∘ .inl) ∧ ∀ m, el a.val[mno (PP s) (.inl m)]! = q.2 m
def MaskBitsIs (a : Array U16 312#usize) (z : s.G.E → Bits (PP s).S.Mask) : Prop :=
  (∀ e < 312, a.val[e]!.val < 2 ^ 12) ∧ ∀ e m, bit a.val[Crt.index e]!.val (mno _ m) = z e m
def ComIs (a : Array U128 2#usize) (x : Bits (Fin (8 * s.c))) : Prop :=
  ∀ k < 256, bit a.val[k / 128]!.val (k % 128) = if h : k < 8 * s.c then x ⟨k, h⟩ else 0
def ShareIs (r : lean.vole.Share) (i : Fin s.τ) (x : Bits Wit × ((PP s).S.Mask → Idx (s.G.n i))) : Prop :=
  WitIs r.witness x.1 ∧ ∀ m t, bit r.masks.val[mno _ m]!.val t = if h : t < s.G.n i + 1 then x.2 m ⟨t, h⟩ else 0
def RowsIs (l : List lean.vole.Share) (r : (PP s).S.Rows) : Prop := l.length = s.b ∧ ∀ q, ShareIs s l[Crt.pos q]! q.1 (r q)
def TotalsIs (l : List lean.vole.Share) (r : (i : Fin s.τ) → Bits Wit × ((PP s).S.Mask → Idx (s.G.n i))) : Prop :=
  l.length = s.τ ∧ ∀ i : Fin s.τ, ShareIs s l[i.val]! i (r i)
def TopsIs (l : List (Array U128 2#usize)) (a : Fin s.τ → Blk) (δ : Blk) : Prop :=
  l.length = s.τ ∧ ∀ i : Fin s.τ, blk l[i.val]!.val[0]! = a i ∧ blk l[i.val]!.val[1]! = a i + δ
/-- A proof of the right length, and what its places hold. -/
def Wf (π : lean.proof.Proof) : Prop := size π.params = s ∧ π.bytes.val.length = s.len
abbrev held (π : lean.proof.Proof) := parse s (Slice U8) (bytes π.bytes.val)
variable {s}
def SaltIs [Ext] [C : Computes s H] (σ : lean.salt.Salt) (d : Dg) : Prop := bits _ σ.bytes = d ∧ C.Keyed256 σ.keys d

/-! ## The model's values on the way -/
def grown (d : Dg) (a : Fin s.τ → Blk) (δ : Blk) : s.G.Leaves Blk :=
  fun i => val (tab H) (growTree (Cipher.node (PP s) d i) (a i) δ _)
def regrown (d : Dg) (c : s.G.Chal) (o : s.G.Pos → Blk) : s.G.Leaves Blk :=
  fun i => val (tab H) (regrowTree (Cipher.node (PP s) d i) _ (part c i) fun t => o ⟨i, t⟩)
def revealed (d : Dg) (a : Fin s.τ → Blk) (δ : Blk) (c : s.G.Chal) : s.G.Pos → Blk :=
  fun q => (val (tab H) (revealTree (Cipher.node (PP s) d q.1) (a q.1) δ _ (part c q.1))).1 q.2
/-- The prover's tapes, and the verifier's. -/
def tapes (d : Dg) (x : s.G.Leaves Blk) : (PP s).S.Tapes := fun i j => val (tab H) (Cipher.leaf (PP s) d i j (x i j))
def tapesBut (d : Dg) (x : s.G.Leaves Blk) (c : s.G.Chal) (h : Fin s.τ → Bits (Fin (8 * s.c))) : (PP s).S.Tapes :=
  fun i j => if j = part c i then (h i, 0, 0) else tapes H d x i j
def digestOf (t : (PP s).S.Tapes) : Bytes := weave fun r => H (.inl (.inr (lane (s.coms fun i j => (t i j).1) r)))
def labelHash (d : Dg) (e : s.G.E) (l : Blk) : Bits (PP s).S.Mask := val (tab H) ((Cipher.ops (PP s)).hash d (fun _ _ => 0) e l)
/-- The tag or intercept of a mask. -/
def maskTag (r : (PP s).S.Rows) (z : s.G.E → Bits (PP s).S.Mask) (m : (PP s).S.Mask) : Gf 128 :=
  ∑ q, s.G.treeWeight q ((r q).2 m) + ∑ e, z e m • s.G.weight e
/-- The constraints r evaluate those of the statement t. -/
def Evals (r : ascon.constraints.RoundConstraints) (t : St (Slice U8)) : Prop :=
  ∀ w p (χ : Fin 1280 → Gf 128) x, Els w.val χ → PointIs p.val x → r.evaluate w p ⦃ y => el y = ∑ k, χ k * high x t k ⦄
/-! ## The laws of the outside calls, under names for `step with` -/
section
variable {H} [Ext] [C : Computes s H]
theorem o_point : type_of% C.point := C.point
theorem o_first : type_of% C.first := C.first
theorem o_second : type_of% C.second := C.second
theorem o_input : type_of% C.input := C.input
theorem o_output : type_of% C.output := C.output
theorem o_salt : type_of% C.salt := C.salt
theorem o_coins : type_of% C.coins := C.coins
theorem o_one : type_of% C.one := C.one
theorem o_two : type_of% C.two := C.two
theorem o_three : type_of% C.three := C.three
theorem o_delta : type_of% C.delta := C.delta
theorem o_digest : type_of% C.digest := C.digest
theorem o_key128 : type_of% C.key128 := C.key128
theorem o_one128 : type_of% C.one128 := C.one128
theorem o_all128 : type_of% C.all128 := C.all128
theorem o_key256 : type_of% C.key256 := C.key256
theorem o_one256 : type_of% C.one256 := C.one256
theorem o_eight256 : type_of% C.eight256 := C.eight256
theorem o_stream : type_of% C.stream := C.stream
end
end VrfRefine.AsconVrf
