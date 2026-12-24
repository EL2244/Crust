import Vrf.Vole.Statement.Cipher
import Vrf.Qrom.Statement.Keyed
/-! # Hidden entries of the AES trees as keyed calls

Keyed calls (designs/d-symmetric/proofs.md, section 3) in correlated trees from a fixed-key cipher, against quantum queries. The secret
holds an offset for each user and a pad for each hidden leaf or label. Nothing but keyed calls and tests reads it. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Quantum Qrom Qrom.Keyed
variable {U J : Type}

abbrev Secret (U J : Type) := (U → Blk) × (J → Blk)
abbrev Calls (U J : Type) := Req (fun _ : Blk => Blk) (Secret U J)
/-- The hidden node with seed δ + up and index x, under the key k. The answer is the sibling T(s) + b s that the proof opens. -/
def nodeCall (u : U) (k up x : Blk) (b : F2) : Calls U J :=
  { key := k, z s := s.1 u + up + x, lam s := orth (s.1 u + up) + b • (s.1 u + up) }
/-- A block of a hidden leaf or label at the argument δ + x, under a pad that cancels in the sums E_0 + E_n. -/
def padCall (u : U) (j : J) (k x : Blk) : Calls U J := { key := k, z s := s.1 u + x, lam s := s.2 j }
/-- A test of a guess at an offset. -/
def tested : Option (Secret U J) → (x : U × Blk) → Bool := fun s x => s.elim false fun s => decide (s.1 x.1 = x.2)
/-- More than Q calls, a call of another form, more than ν calls under one key, or two with the same key and argument. -/
def Wild (Q ν : ℕ) (s : Secret U J) (l : Keyed.Log (fun _ : Blk => Blk) (Secret U J)) : Prop :=
  Q < l.length ∨ (∃ r ∈ l, (∀ u k up x b, r.1 ≠ nodeCall u k up x b) ∧ ∀ u j k x, r.1 ≠ padCall u j k x) ∨
    (∃ k, ν < l.countP (·.1.key = k)) ∨ ¬ (l.map fun r => (r.1.key, r.1.z s)).Nodup
/-- With uniform answers in place of the hidden entries, an event moves by √(8 ν W / 2^128) and small terms. For ν = 2 this is
√(16 W / 2^128). W counts each batch of calls as a round. -/
def KeyedTrees : Prop := ∀ (U J G α : Type) [Fintype U] [Fintype J] (RG : G → Type) (E : Env G RG) (a : G → Bool)
  (p : Prog (Call (fun _ : Blk => Blk) (Secret U J) (U × Blk) G) (Call.Reply (fun _ => Bool) RG) α) (q d h b Q ν : ℕ) V,
  0 < ν → Tabled E a → Counted (Call.oracle a) Call.counted 1 q d h p → Law.Calls Call.batch p b →
  |chance (unif _) tested E true p V - chance (unif _) tested E false p V| ≤
    √(8 * ν * Core.work q (max d b) h / 2 ^ 128) + 2 * Q * ν / 2 ^ 128 + chance (unif _) tested E false p fun r => Wild Q ν r.2.1 r.2.2
/-- The real answers are what the prover computes: the opened sibling, and the blocks of a leaf or label as sums. -/
def KeyedAnswers : Prop := ∀ (P : Params) (g : (z : Z P) → V P z) (σ : Dg) (s : Secret Unit Unit),
  let key := fun a => val g (aes256 σ a); let ans := fun c : Calls Unit Unit => val g (aes128 c.key (c.z s)) + c.lam s
  (∀ i n j up b, ans (nodeCall () (key (nodeAt i.val (n + 1))) up (idx j) b) =
    val g (node P σ i n j (s.1 () + up)) + b • (s.1 () + up)) ∧
  ∀ a a' x, ans (padCall () () (key a) x) + ans (padCall () () (key a') x) =
    val g (under σ a (s.1 () + x)) + val g (under σ a' (s.1 () + x))
end Vrf.Vole.Cipher
