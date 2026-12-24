import VrfRefine.TableVrf.Statement.Trees
import Vrf.Core.Statement.Laws
import Vrf.Hash.Secrecy.Statement
import Vrf.Hash.Bias.Statement.Schemes
/-! # The games of Vrf.Core, played with the crate's table and chain tree

Under a fixed hash g the honest parties and the verifier run the translated calls, over any outside calls that compute g. The
attacker calls g as an oracle on byte strings. A game in the random oracle model is the mean of these games over g. -/
noncomputable section
namespace VrfRefine.TableVrf
open Classical Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash Vrf.Core Common Quantum MeasureTheory
/-- The mean over a uniform function. By Fits and Lottery.Runs each value below is, at each g, a chance in the model's game, so it
is integrable by Vrf.Core.Laws.Means. -/
def avg (f : (Bytes → Node) → ℝ) : ℝ := ∫ g, f g ∂Measure.infinitePi fun _ => (unif Node).toMeasure
/-- What a call returns, or nothing if it fails. -/
def got {α : Type} (c : Result (Option α)) : Option α := if h : ∃ a, c = ok a then h.choose else none
def word (n : ℕ) : U32 := ⟨.ofNat 32 n⟩
/-- Bytes as a slice, if they fit one. -/
def onSlice {α : Type} (b : Bytes) (k : Slice U8 → Result α) : Result α := vec b >>= fun v => k v.deref
/-- Messages are slices. -/
def named {K S : Type} : Point K S (Slice U8) → Point K S Bytes
  | .salt s => .salt s | .secret s c => .secret s c | .step x => .step x | .leaf t c x => .leaf t c x
  | .parent l r => .parent l r | .output k c j x m => .output k c j x (bytes m.val)
/-- e sends each point to the string that the crate hashes. -/
def Spells {a b : ℕ} (e : Point (Str a) (Str b) (Slice U8) ↪ Bytes) : Prop := ∀ p, e p = (named p).bytes

/-- Other code for a scheme. -/
structure Code (S : Scheme Bytes (Nodes Bytes)) where
  keygen : Prog Bytes (Nodes Bytes) (S.PK × S.SK)
  eval : S.PK → S.SK → S.In → Prog Bytes (Nodes Bytes) (Option S.Out)
  prove : S.PK → S.SK → S.In → S.Aux → Prog Bytes (Nodes Bytes) ((Option S.Proof × S.Leak) × S.SK)
  verify : S.PK → S.In → S.Proof → Prog Bytes (Nodes Bytes) (Option S.Out)
abbrev Code.scheme {S} (C : Code S) := S.recode C.keygen C.eval C.prove C.verify
/-- The code has the laws of S under g. -/
structure Code.Fits {S} (C : Code S) (g : Bytes → Node) : Prop where
  keygen : Agree (.fixed g) S.keygen C.keygen
  eval : ∀ k s x, Agree (.fixed g) (S.eval k s x) (C.eval k s x)
  prove : ∀ k s x a, Agree (.fixed g) (S.prove k s x a) (C.prove k s x a)
  verify : ∀ k x π, Agree (.fixed g) (S.verify k x π) (C.verify k x π)
/-- Bias.late at a fixed hash. -/
def late {K B Show : Type} (g : Bytes → Node) (β : K → PMF B) (last : K × B → Show → Prog Bytes (Nodes Bytes) Prop)
    (A : Bias.Owner Bytes Node K B Show) : ℝ :=
  (Env.fixed g).Pr do let r ← A.serve (Bias.register β) none; r.2.elim (pure False) (last · r.1)
/-- These games have the same value with the code C as with S, for each attacker, and so for the shadows of quantum ones. The
bounds on bias of Vrf.Hash.Bias speak of displays, steers and Bias.steers. -/
def Carries (S : Scheme Bytes (Nodes Bytes)) (C : (Bytes → Node) → Code S) : Prop :=
  let E := rom Bytes; let S' g := (C g).scheme
  (∀ A, avg (fun g => (S' g).forks (.fixed g) A) = S.forks E A) ∧
  (∀ T A, avg (fun g => (S' g).wrong (.fixed g) T A) = S.wrong E T A) ∧
  (∀ A, avg (fun g => (S' g).collides (.fixed g) A) = S.collides E A) ∧
  (∀ T A, avg (fun g => (S' g).hits (.fixed g) T A) = S.hits E T A) ∧
  (∀ w A, avg (fun g => (S' g).displays (.fixed g) w A) = S.displays E w A) ∧
  (∀ m N χ w (A : S.Owner m N), avg (fun g => (S' g).steers (.fixed g) χ w A) = S.steers E χ w A) ∧
  (∀ (K B : Type) k β (key : K × B → S.In → Option S.PK) W A,
    avg (fun g => late g β (fun f σ => Bias.Holds (W f) <$> Bias.accepted (S' g).toVerifier (key f) (k := k) σ) A) =
      Bias.steers β (fun f => Bias.accepted S.toVerifier (key f)) W A) ∧
  ∀ U : S.Users, let T := S.system U; let T' g := (S' g).system U
    (∀ A, avg (fun g => (T' g).real (.fixed g) A) = T.real E A) ∧
    (∀ μ A, avg (fun g => (T' g).pseudorandom (.fixed g) μ A) = T.pseudorandom E μ A) ∧
    (∀ n A, avg (fun g => (T' g).chance (.fixed g) ((T' g).predicts n) A) = T.chance E (T.predicts n) A) ∧
    (∀ A, avg (fun g => (T' g).chance (.fixed g) (Scheme.lies (S := S' g) U) A) = T.chance E (Scheme.lies U) A) ∧
    ∀ A, avg (fun g => (T' g).chance (.fixed g) (Scheme.mauls (S := S' g) U) A) = T.chance E (Scheme.mauls U) A
/-- Under the hash g, honest proofs never fail. -/
def Sound {S} (C : Code S) (g : Bytes → Node) : Prop := (∀ x a, C.scheme.gapAt (.fixed g) x a = 0) ∧ ∀ (U : C.scheme.Users) due A,
  (C.scheme.system U).chance (.fixed g) (Scheme.gaps (S := C.scheme) U due) A = 0 ∧
  (C.scheme.system U).chance (.fixed g) (Scheme.errs (S := C.scheme) U) A = 0
/-- The code is as close to the ideal game of M as Secrecy.Secret says of the model. -/
def Hides {S} (C : (Bytes → Node) → Code S) (U : S.Users) [Fintype S.Out] [Nonempty S.Out] (M : (S.system U).Sim) (δ ε : ℝ) : Prop :=
  let T g := (C g).scheme.system U
  (∀ A (q d h : ℕ), Delay.Plays Sum.isLeft q d h A → |avg (fun g => (T g).real (.fixed g) A) -
    (rom Bytes).Pr ((M.game fun _ => unif S.Out).run A ())| ≤ 2 * √(q * d * δ) + h * δ + ε) ∧
  ∀ (A : (S.system U).Tester) (q d h : ℕ), Delay.Plays Sum.isLeft q d h A →
    |avg fun g => (T g).pseudorandom (.fixed g) (fun _ => unif S.Out) A| ≤ 2 * (2 * √(q * d * δ) + h * δ + ε)
/-- The figures of the page, q/2^128 and 2q/2^64 where q counts all queries, as Secrecy.Figures has them. A yes counts under public keys that meet P. -/
def Figures {S} (C : (Bytes → Node) → Code S) (U : S.Users) [Fintype S.Out] [Nonempty S.Out] (M : (S.system U).Sim) (ε : ℝ)
    (P : (S.system U).Pub → Prop) : Prop :=
  let δ (A : (S.system U).Player Prop) := |avg (fun g => ((C g).scheme.system U).real (.fixed g) (Secrecy.only P A)) -
    (rom Bytes).Pr ((M.game fun _ => unif S.Out).run (Secrecy.only P A) ())|
  (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → δ A ≤ q / 2 ^ 128 + ε) ∧
  ∀ (A : Attacker _ _ (Two (Nodes Bytes) (S.system U).Reply) Prop) (q h : ℕ), A.Caps Sum.isLeft 1 q q h →
    δ A.shadow ≤ 2 * (q + h) / 2 ^ 64 + ε
/-- The bounds Bias.Lists and Bias.Unbiased with the code, where a check takes v calls of the hash. -/
def Fair {S} (C : (Bytes → Node) → Code S) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out] (v : ℕ) : Prop := let c : ℝ := 3 / 2 ^ 256
  (∀ (k : ℕ) (W : S.PK → List (S.In × S.Out) → Prop) (ε : ℝ), 0 ≤ ε →
    (∀ pk, ¬ W pk [] ∧ Textbook.pr (unif (S.In → S.Out)) (Bias.Meets (W pk)) ≤ ε) →
    let P (A : Prog Bytes (Nodes Bytes) (List S.Claim)) :=
      avg fun g => (C g).scheme.displays (.fixed g) (fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, (pk, z) ∈ L) fun _ => A
    Bias.Both (fun _ => true) (fun A q => Leaves (·.length ≤ k) A → let N : ℝ := q + k * v; P A ≤ N * ε + N ^ 2 * c)
      fun A q => Leaves (·.length ≤ k) A → let N : ℝ := q + k * v; P A ≤ 10 * N ^ 2 * ε + 10 * N ^ 3 * c) ∧
  ∀ (m : ℕ) (N : Type) (χ : PMF (Fin m → S.In)) (want : S.Fixed m N → (Fin m → Option S.Out) → Prop) (μ : ℝ),
    (∀ i, Textbook.pr χ (fun x => ∃ j, x j = i) ≤ μ) → 0 ≤ μ →
    let P (b : Bool) A (q : ℕ) := Bias.Within (q + m * v + m) c μ b (avg fun g => (C g).scheme.steers (.fixed g) χ want fun _ => A)
      (S.allowed (rom Bytes) χ want (fun _ => A) (unif S.Out))
    Bias.Both Sum.isLeft (P false) (P true)

namespace Table
variable (e : Point Table.Key Half (Slice U8) ↪ Bytes) (X : Ext)
def owner (s : Node) : Result table.SecretKey := types.Seed.from_bytes (arr 32#usize s) >>= table.SecretKey.generate
def keyOf (s : Node) : Table.Key := (got do
  let k ← owner X s; let u ← table.SecretKey.impl.public_key k; let b ← u.to_bytes; ok (some (fixed 48 b.val))).getD 0
/-- The crate's calls, on a key made from the seed, which is what a corruption shows. A game hands an owner the key that its seed gives. For other pairs, which no run reaches and the crate
cannot hold, the model's code stands. -/
def code : Code (Table.scheme e 20) where
  keygen := do let s ← sample (unif Node); pure (keyOf X s, s)
  eval pk s x := if pk = keyOf X s then pure (got do
      let k ← owner X s; let y ← k.evaluate (word x.1) x.2; let b ← types.Output.to_bytes y; ok (some (fixed 32 b.val)))
    else (Table.scheme e 20).eval pk s x
  prove pk s x a := if pk = keyOf X s then pure ((got do let k ← owner X s; let p ← k.prove (word x.1); ok (some (proof p)), ()), s)
    else (Table.scheme e 20).prove pk s x a
  verify pk x π := pure ((got (onSlice (.ofFn pk) fun k => onSlice (wire π) fun p => check k (word x.1) x.2 p)).map (fixed 32 ·.val))
/-- Under each hash the code is correct, and a fork gives a collision. In the random oracle model each game has the model's
value, so forks are as rare as collisions among 44 more calls. -/
def Plays : Prop := ∀ e, Spells e →
  (∀ g X, Computes g X → (code e X).Fits g ∧ Sound (code e X) g ∧
    ∀ A, (code e X).scheme.forks (.fixed g) A ≤ collision (.fixed g) (oracle e) ((Table.finder e 20).run A ())) ∧
  ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) → Carries _ (fun g => code e (F g)) ∧
    Rare (fun A : Unit → Prog _ _ ((Table.scheme e 20).Claim × Table.Proof) => avg fun g => (code e (F g)).scheme.forks (.fixed g) A) All 44
def Secret : Prop := ∀ e, Spells e → ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) → ∀ (n : ℕ) corrupt, n ≤ 2 ^ 128 →
  Hides (fun g => code e (F g)) (Table.users e 20 n corrupt) (Secrecy.Table.layout e 20 n corrupt).sim (1 / 2 ^ 128)
    ((n * (3 * 2 ^ 20 + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129)
/-- Bias, and up to 2^40 keys whose salts differ. -/
def Page : Prop := ∀ e, Spells e → ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) →
  (∀ [Fintype (Slice U8)], Fair (fun g => code e (F g)) 22) ∧ ∀ (n : ℕ) corrupt, n ≤ 2 ^ 40 → Figures (fun g => code e (F g))
    (Table.users e 20 n corrupt) (Secrecy.Table.layout e 20 n corrupt false).sim (1 / 2 ^ 133) Secrecy.Apart
end Table

namespace Chain
open chain_tree
variable (e : Point Node Node (Slice U8) ↪ Bytes) (l : Layout) (X : Ext)
/-- The slot at a position. -/
def slot : Layout → shape.Pos → U32
  | .Consecutive, p => word (1024 * p.1 + p.2)
  | .Interleaved, p => word (p.1 + 1024 * p.2)
/-- A new key for each call. Owns says that the cache of an older one changes nothing. -/
def owner (s : Node) : Result SecretKey := types.Seed.from_bytes (arr 32#usize s) >>= (SecretKey.generate · l)
def keyOf (s : Node) : Node := (got do
  let k ← owner l X s; let u ← k.public_key; let b ← u.to_bytes; ok (some (fixed 32 b.val))).getD 0
def code : Code (ChainTree.scheme e shape) where
  keygen := do let s ← sample (unif Node); pure (keyOf l X s, s)
  eval pk s x := if pk = keyOf l X s then pure (got do
      let k ← owner l X s; let y ← k.evaluate (slot l x.1) x.2; let b ← types.Output.to_bytes y.1; ok (some (fixed 32 b.val)))
    else (ChainTree.scheme e shape).eval pk s x
  prove _ s x _ := pure ((got do let k ← owner l X s; let p ← k.prove (slot l x.1); ok (some (proof p.1)), ()), s)
  verify pk x π :=
    pure ((got (onSlice (.ofFn pk) fun k => onSlice (wire π) fun p => check l k (slot l x.1) x.2 p)).map (fixed 32 ·.val))
def Plays : Prop := ∀ e l, Spells e →
  (∀ g X, Computes g X → (code e l X).Fits g ∧ Sound (code e l X) g ∧
    ∀ A, (code e l X).scheme.forks (.fixed g) A ≤ collision (.fixed g) (oracle e) ((ChainTree.finder e shape).run A ())) ∧
  ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) → Carries _ (fun g => code e l (F g)) ∧
    Rare (fun A : Unit → Prog _ _ ((ChainTree.scheme e shape).Claim × ChainTree.Proof) =>
      avg fun g => (code e l (F g)).scheme.forks (.fixed g) A) All 2070
def Secret : Prop := ∀ e l, Spells e → ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) → ∀ (n : ℕ) corrupt,
  Hides (fun g => code e l (F g)) (ChainTree.users e shape n corrupt) (Secrecy.chainLayout e shape n corrupt).sim
    (n * 2 ^ 20 / 2 ^ 256) ((n * (2 ^ 10 * 1026 + 1)) ^ 2 / 2 ^ 257)
def Page : Prop := ∀ e l, Spells e → ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) →
  (∀ [Fintype (Slice U8)], Fair (fun g => code e l (F g)) 1035) ∧ ∀ (n : ℕ) corrupt, n ≤ 2 ^ 40 → Figures (fun g => code e l (F g))
    (ChainTree.users e shape n corrupt) (Secrecy.chainLayout e shape n corrupt).sim (1 / 2 ^ 133) fun _ => True
end Chain
end VrfRefine.TableVrf
