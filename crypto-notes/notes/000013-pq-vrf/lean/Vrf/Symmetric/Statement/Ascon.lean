import Vrf.Symmetric.Statement.Frame
import Vrf.Symmetric.Keys.Statement.Stages
import Vrf.Math.Ascon.Chi
import Vrf.Vole.Statement.Claims
import Vrf.Vole.Gadget.Statement
/-! # The Ascon VRF (designs/d-symmetric/README.md, section 3; the crate in rust/)

The key, its lift w, its place in the state, the self-binding public key and the expansion of the matrices are those of
Keys/Statement/Stages.lean. Rounds count from 0 here and from 1 on the page. -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vrf.Ascon Vole
open Keys (Key lift place half)
open Nizk (World)

abbrev Block := State F2
/-- Λ(0, 0, 0, k₁, k₂). -/
def mask (k : Key) : Block := lin (put 3 (k.1, k.2.1))
/-- F(k, h). -/
def fn (k : Key) (h : Block) : Block := perm (h + place k) + mask k
/-- The key with P₁₁. -/
abbrev T : Keys.Stages := Keys.selfBinding (fwd 0 11)
abbrev Mat := Matrix (Fin 160) (Fin 200) F2
abbrev PK := Math.Bits 128 × Math.Bits 160 × Math.Bits 160
/-- d holds H(seed), M₁ and M₂, and h is H(pk, x). -/
abbrev St (In : Type) := Stmt PK In Block (Block × Mat × Mat) Block Unit
variable {In : Type}

/-! ## The witness and the constraints -/
abbrev Wit := Fin 128 ⊕ Fin 712
def Wit.num : Wit → ℕ | .inl i => i | .inr i => 128 + i
/-- Bit n of a state. -/
def flat {K : Type} (s : State K) (n : ℕ) : K := s (Fin.ofNat 5 (n / 64)) n
/-- k₁, k₂, k₁ AND k₂, the state after round 6 of the value's call and of the key's call, and k₃. -/
def witness (s : St In) (k : Key) : Bits Wit := fun i => let n := i.num
  if h : n < 192 then lift k ⟨n, by omega⟩ else if n < 512 then flat (fwd 0 6 (s.h + place k)) (n - 192)
  else if n < 832 then flat (fwd 0 6 (s.d.1 + place k)) (n - 512) else k.2.2 (Fin.ofNat 8 (n - 832))
/-- The offset δ. -/
def offset (k : Key) : Bits (Fin 128) := fun i => lift k (i.castLE (by omega))
section
variable {K : Type} [CommRing K] [Algebra F2 K] (x : Wit → K)
def wire (n : ℕ) : K := if h : n < 128 then x (.inl ⟨n, h⟩) else if h' : n < 840 then x (.inr ⟨n - 128, by omega⟩) else 0
/-- The wires of w, in its order. -/
def lifted (c : ℕ) : K := if c < 192 then wire x c else wire x (640 + c)
def state (a : ℕ) : State K := fun i j => wire x (a + 64 * i.val + j.val)
def up (s : Block) : State K := map (algebraMap F2 K) s
/-- A function of the key that acts on columns, read off at lanes of zeros and ones as an affine function of w. -/
def affine (f : Key → Block) : State K := fun i j =>
  let c := f (0, 0, 0); let a := f (1, 0, 0) + c; let b := f (0, 1, 0) + c
  up c i j + up a i j * lifted x j.val + up b i j * lifted x (64 + j.val) +
    up (f (1, 1, 0) + c + a + b) i j * lifted x (128 + j.val) + up (f (0, 0, 1) + c) i j * lifted x (192 + j.val)
/-- The state after the first boxes, at the point h. -/
def start (h : Block) : State K := affine x fun k => layer sbox (h + place k + const 0)
/-- The state after round 11, from the value y. -/
def finish (y : Block) : State K := affine x fun k => layer unbox (unlin y + put 3 (k.1, k.2.1)) + const 11
/-- The state after round 11 of the key's call, p + M w. -/
def unmask (s : St In) : State K := fun i j => let n := 64 * i.val + j.val
  let row (p : Math.Bits 160) (M : Mat) (r : Fin 160) := algebraMap F2 K (p r) + ∑ c, algebraMap F2 K (M r c) * lifted x c
  if n < 160 then row s.pk.2.1 s.d.2.1 (Fin.ofNat _ n) else row s.pk.2.2 s.d.2.2 (Fin.ofNat _ (n - 160))
/-- Three rounds forwards meet two backwards, after round 4 and after round 9. -/
def gap (a m z : State K) (second : Bool) : State K :=
  if second then chiFwd 6 3 m + chiBack 9 2 z else chiFwd 1 3 (lin a) + chiBack 4 2 m
/-- Each entry is a bit, and the third lane is the product of the first two. -/
def quad (n : Fin 904) : K :=
  if n.val < 840 then wire x n * wire x n + wire x n else wire x (n - 840) * wire x (n - 776) + wire x (n - 712)
/-- Constraint 640 c + 320 b + 64 i + j, where call c = 0 gives the value. -/
def high (s : St In) (n : Fin 1280) : K :=
  flat ((if n.val < 640 then gap (start x s.h) (state x 192) (finish x s.y) else gap (start x s.d.1) (state x 512) (unmask x s))
    (decide (320 ≤ n.val % 640))) (n.val % 320)
end
abbrev rel (In K : Type) [Field K] [Algebra F2 K] : Rel K Wit Empty :=
  plain (fun (_ : St In) n x => quad x n) fun s n x => high x s n
/-- k opens pk, and y = F(k, h). -/
def Valid (s : St In) (k : Key) : Prop := T.Opens s.d s.pk k ∧ s.y = fn k s.h
/-- The key in a string. -/
def keyOf (w : Bits Wit) : Key := (fun j => wire w j.val, fun j => wire w (64 + j.val), fun j => wire w (832 + j.val))

/-! ## The frame -/
/-- The hashes K, M, N of the key and the hash F of inputs. M and N give strings in D₁ and D₂. -/
abbrev Hash (In : Type) := T.Pt ⊕ PK × In
section
variable {Z Z' Q : Type} {V : Z → Type} {V' : Z' → Type} {A : Q → Type} (X : Keys.Expand T V') (In : Type)
abbrev Ans : Hash In → Type := Two X.Ans fun _ => Block
def law : (z : Hash In) → PMF (Ans X In z) := X.law _ fun _ => unif Block
variable {X In} in
/-- Code of the key, whose expansion runs on the proof's oracles through e. -/
def run {α : Type} (e : (z : Z') → Prog Z V (V' z)) (p : X.Run (fun _ : PK × In => Block) α) : World (Ans X In) V α :=
  p.via fun | .inl z => left (call z) | .inr z => right (e z)
theorem plain_read {e : (z : Z') → Prog Z V (V' z)} (he : ∀ z, NoDraw (e z)) (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d))
    (pk : PK) : NoDraw (run (In := In) e (X.read _ pk)) :=
  Hop.noDraw_via (fun _ d₁ d₂ => Hop.noDraw_bind (p := right (X.x₁ d₁)) (Hop.noDraw_via (h₁ _) fun _ => Hop.noDraw_call _) fun _ =>
    Hop.noDraw_bind (p := right (X.x₂ d₂)) (Hop.noDraw_via (h₂ _) fun _ => Hop.noDraw_call _) fun _ => trivial) fun
  | .inl _ => fun _ => trivial | .inr z => Hop.noDraw_via (he z) fun _ => Hop.noDraw_call _
@[reducible] def frame (e : (z : Z') → Prog Z V (V' z)) (he : ∀ z, NoDraw (e z)) (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d)) :
    Frame (Ans X In) V (Bits Wit) (Bits (Fin 128)) where
  PK := PK
  Key := Key
  In := In
  Val := Block
  D := Block × Mat × Mat
  H := Block
  X := Unit
  keygen := do let s ← sample (unif _); let k ← sample (unif Key); (·, k) <$> run e (X.commit _ s k)
  offset := offset
  read pk := run e (X.read _ pk)
  point pk x := call (R := Ans X In) (.inr (pk, x))
  extra _ _ _ := pure ()
  opens pk d := T.Opens d pk
  fn := fn
  witness s k := pure (witness s k)
  plain := ⟨plain_read X In he h₁ h₂, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩
end

/-! ## The crate: AES trees -/
/-- The tables G, a challenge of b bits, commitments of c bits, and the orders of bits, products and commitments. -/
structure Setting where
  (G : Gadget) (b c : ℕ) (Lane : Type) (toK : Cipher.Blk ≃ₗ[F2] G.K) (eno : G.E → ℕ) (sno : G.Spare → Fin 128)
  (lane : G.Leaves (Bits (Fin c)) → Fin 8 → Lane)
/-- The crate's sets (τ, b, c): recommended, fast and slow. Statement/Bytes.lean gives their orders. -/
def Setting.Crate (u : Setting) : Prop :=
  ∃ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], u.G = Crt.even s.1 s.2.1 ∧ u.b = s.2.1 ∧ u.c = s.2.2
variable (In) (u : Setting)
@[reducible] def params : Cipher.Params :=
  { u with tl := 712, dm := 8, nq := 904, nh := 1280, thr := 2 ^ (u.b - 64) / 9, St := St In, Y := Block,
           quad := fun _ n x => quad x n, high := fun s n x => high x s n, shown := (·.y) }
abbrev Aes256 : (Math.Bits 256 × Bool × Math.Bits 128) ⊕ Empty → Type := Two (fun _ => Math.Bits 128) fun _ => Unit
abbrev expand : Keys.Expand T Aes256 :=
  ⟨Math.Bits 256, Math.Bits 256, Keys.stream Keys.counter Keys.rows, Keys.stream Keys.counter Keys.rows⟩
attribute [local irreducible] NoDraw in
theorem plain_stream (d) : NoDraw (expand.x₁ d) :=
  Hop.noDraw_map _ (Hop.noDraw_each fun _ => Hop.noDraw_via (Hop.noDraw_call _) fun _ => Hop.noDraw_call _)
/-- The matrices come from the AES-256 of the proof. -/
def shared (P : Cipher.Params) (z : (Math.Bits 256 × Bool × Math.Bits 128) ⊕ Empty) : Prog (Cipher.Z P) (Cipher.V P) (Aes256 z) :=
  z.rec (fun c => call (R := Cipher.V P) (.inr (.inr c))) (·.elim)
attribute [local irreducible] NoDraw in
@[reducible] def aesFrame (P : Cipher.Params) :=
  frame expand In (shared P) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream
/-- The proof whose salt hashes name s. A query stands for at most t guesses. -/
def aesSystem (P : Cipher.Params) (name : P.St → P.St) (t : ℕ) :=
  (naming (R := P.R) (Cipher.ops P) name).system (Faker.naming (Cipher.faker P) name) (.fixed P.R ((), fun _ _ => ())) True t
/-- **The Ascon VRF of the crate.** The salt hashes (pk, x, y), and outputs have 256 bits. -/
def crate := (aesFrame In (params In u)).scheme (aesSystem (params In u) Stmt.name 0) Cipher.Dg
/-- Its oracles, but for H′. -/
def aesWorld : Env _ (Two (Ans expand In) (Cipher.V (params In u))) := beside (.random (law expand In)) (Cipher.ideal _)

/-! ## Hashed trees -/
/-- lean.py has derived coins. The rules for quantum queries (proofs.md, section 8) have keyed or fresh coins. -/
@[reducible] def lean (G : Gadget) (c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent) (t : ℕ) : LeanForm :=
  { G, Tail := Fin 712, Pad := Empty, Com := Bits (Fin c), dm := 8, ln := 4, z := s, co, t, Head := Fin 128,
    R := rel In G.K, sa := .hashed }
/-- The matrices come straight from their hashes. -/
abbrev direct : Keys.Expand T fun _ : Empty => Unit := T.direct _
@[reducible] def hashFrame {Z : Type} (V : Z → Type) := frame (V := V) direct In (·.elim) (·.elim) (fun _ => trivial) fun _ => trivial
variable (G : Gadget) (c : ℕ) (s : Sizes) (co : Coins s.Key s.Sent)
def hashSystem (F : LeanForm) (a : F.R.Say) (name : F.R.St → F.R.St) :=
  (naming (S := F.S) F.ops name).system (Faker.naming (S := F.S) F.faker name) (.fixed (S := F.S) F.R a) F.co.once F.t
/-- **The Ascon VRF with hashed trees.** -/
def hashed := (hashFrame In _).scheme (hashSystem (lean In G c s co 0) ((), fun _ _ => ()) Stmt.name) Cipher.Dg
def hashWorld : Env _ (Two (Ans direct In) (Pt.Ans (R := rel In G.K) (X := leanSpace G (Fin 128) (Fin 712) Empty (Bits (Fin c)) 8 4 s))) :=
  Nizk.rom (.random (law direct In)) Pt.law
end Vrf.Symmetric.AsconVrf
