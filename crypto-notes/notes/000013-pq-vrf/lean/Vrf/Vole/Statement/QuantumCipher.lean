import Vrf.Vole.Statement.QuantumHide
/-! # Zero knowledge against quantum queries: one tree from an ideal cipher

The proof is that of one hash tree with a running transcript, where each hash takes the statement. Its nodes and leaves are
computed by an ideal cipher. The key is the seed with the part A of a short salt, and a block is the part B with a counter. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom

/-- The number of inner nodes above a hidden leaf. -/
def Tr.above {P ι : Type} (hid : ι → Prop) : Tr P ι → ℕ
  | .leaf _ => 0
  | .node p l r => if ∀ x ∈ (Tr.node p l r).leaves, ¬ hid x then 0 else l.above hid + r.above hid + 1
/-- Counters name nodes and leaves one to one. A leaf has nb blocks, which cut turns into a uniform tape. The hidden nodes of
a proof have at most h blocks. -/
structure CipherTree extends Whole where
  (A B Ctr : Type) [finA : Fintype A] [finB : Fintype B] [neA : Nonempty A] [neB : Nonempty B] (nb h : ℕ)
  (blk : B × Ctr ↪ Seed) (ctr : P × Bool ⊕ (Σ i, Idx (G.n i)) × Fin nb ↪ Ctr)
  (cut : (i : Fin G.τ) → (Fin nb → Seed) → toWhole.S.Tape i) (even : ∀ i, (unif _).map (cut i) = unif _)
  (name : R.St × z.Sent ↪ z.Salt) (direct : sa = .direct name)
  few : ∀ c, Whole.size (F := toWhole) c ≤ cap → 2 * (tree.1.above (Whole.hid (F := toWhole) c) + tree.2.above (Whole.hid (F := toWhole) c)) + nb * G.τ ≤ h
  /-- The short salt is a hash of the statement, or it is the part that is sent. -/
  sent : Option (z.Sent ≃ A × B)
attribute [instance] CipherTree.finA CipherTree.finB CipherTree.neA CipherTree.neB
/-- With a running transcript, whose points hold whole transcripts. -/
structure Ciphered extends CipherTree where
  script : Script (S := toCipherTree.toWhole.S) R z.Salt ↪ z.D
namespace CipherTree
variable (F : CipherTree) {G α : Type} {RG : G → Type}
abbrev Pts := Pt (S := F.S) F.R F.X
abbrev Ans : F.Pts → Type := Pt.Ans
/-- The hash for short salts, and the cipher in both directions. -/
abbrev More := F.z.Salt ⊕ (F.Seed × F.A) × Bool × F.Seed
abbrev MoreAns : F.More → Type := Two (fun _ => F.A × F.B) fun _ => F.Seed
abbrev Below (RG : G → Type) := World (Two RG F.MoreAns) F.Ans
def more (c : F.More) : F.Below RG (F.MoreAns c) :=
  call (R := Two (Two RG F.MoreAns) F.Ans) (.inl (.inr c))
def short (σ : F.z.Salt) : F.Below RG (F.A × F.B) :=
  F.sent.elim (F.more (.inl σ)) fun ι => pure (if h : ∃ x, F.name x = σ then ι h.choose.2 else Classical.arbitrary _)
def enc (σ : F.z.Salt) (s : F.Seed) (x : F.P × Bool ⊕ F.Leaf × Fin F.nb) : F.Below RG F.Seed := do
  let d ← F.short σ; F.more (.inr ((s, d.1), true, F.blk (d.2, F.ctr x)))
/-- Nodes and leaves are encryptions. All other calls pass. -/
def route : (c : (G ⊕ F.More) ⊕ F.Pts) → F.Below RG (Two (Two RG F.MoreAns) F.Ans c)
  | .inr (.node σ p s) => do pure (← F.enc σ s (.inl (p, false)), ← F.enc σ s (.inl (p, true)))
  | .inr (.leaf σ i j s) => F.cut i <$> all fun n => F.enc σ s (.inr (⟨i, j⟩, n))
  | c => call c
/-- The player's calls. The hashes for nodes and leaves do not exist here, and give a constant. -/
def split {P : Type} : (c : Ask G (F.Pts ⊕ F.More) F.R.St Unit) → Asker (Two RG F.MoreAns) F.Ans F.R.St Unit P
    (c.Reply RG (Two F.Ans F.MoreAns) P)
  | .other g => call (R := Ask.Reply (Two RG F.MoreAns) F.Ans P) (.other (.inl g))
  | .hash (.inr c) => call (R := Ask.Reply (Two RG F.MoreAns) F.Ans P) (.other (.inr c))
  | .hash (.inl z) => if z matches .node .. | .leaf .. then pure (Classical.arbitrary (F.Ans z)) else
      .ask (.hash z) .ret
  | .prove s u => call (R := Ask.Reply (Two RG F.MoreAns) F.Ans P) (.prove s u)
/-- The side world, a random oracle for short salts, the ideal cipher, and the other random oracles. -/
def world (E : Env G RG) := rom (Core.beside E (Core.beside (.random fun _ : F.z.Salt => unif (F.A × F.B))
  (Core.idealCipher (F.Seed × F.A) F.Seed))) (Pt.law (S := F.S) (R := F.R) (X := F.X))
end CipherTree
/-- A statement that comes again gets the same reply. -/
def remember {G Z St P : Type} {RG : G → Type} {V : Z → Type} : (c : Ask G Z St Unit) → List (St × Option P) →
    Asker RG V St Unit P (c.Reply RG V P × List (St × Option P))
  | .prove s u, l => (l.find? fun y => decide (y.1 = s)).elim
      ((fun π => (π, (s, π) :: l)) <$> call (R := Ask.Reply RG V P) (.prove s u)) fun y => pure (y.2, l)
  | c, l => (·, l) <$> call c
namespace CipherTree
variable (F : CipherTree)
/-- All blocks of a tree. -/
def blocks : ℕ := (2 + F.nb) * (F.tree.1.leaves ++ F.tree.2.leaves).length
/-- The load on a pair of the cipher, with μ slots for each short salt. -/
def load (μ : ℕ) : ℝ := (2 * μ + F.h * μ * card F.B / card F.Seed) / card F.Seed
/-- A new proof clashes with a planted triple, or its opened nodes meet one. -/
def clash (μ : ℕ) : ℝ := F.h * (μ + F.h + F.h * μ * card F.B / card F.Seed) / card F.Seed + F.blocks * F.load μ
/-- Five seeds of some node give the same commitments. -/
def classes : ℝ := let M : ℝ := card F.Seed - F.blocks
  card (F.A × F.B) * (F.tree.1.leaves ++ F.tree.2.leaves).length * (card F.Seed).choose 5 *
    (((card F.Seed / M) ^ F.nb / card F.Com) ^ 4 + (16 / M ^ 2) ^ 4)
end CipherTree
namespace Ciphered
variable (F : Ciphered)
abbrev C := running (S := F.S) F.R F.X F.script
abbrev ops := wholeOps F.G F.z F.tree F.cap F.C F.sa F.co
abbrev faker := wholeFaker F.G F.z F.tree F.cap F.C F.script rfl F.sa F.co
abbrev Player {G : Type} (RG : G → Type) := Asker RG (Two F.Ans F.MoreAns) F.R.St Unit (Proof F.ops)
def bound (μ n : ℕ) (W crowd : ℝ) : ℝ := √(W * F.load μ) + 2 * (√(W * (16 / card F.Seed ^ 2)) + F.classes) + √(W * F.co.load) +
  n * (F.clash μ + 2 * F.faker.stuck) + (F.h * n).choose (μ + 1) / card F.Seed ^ μ + crowd
/-- The gap between the prover, with a uniform key for each user, and the simulator of hash trees, both on the cipher.
crowd bounds the chance that more than μ proofs share a short salt. -/
def Hides (keep : Bool) (j μ : ℕ) (crowd : (q d h n : ℕ) → ℝ) : Prop :=
  ∀ (G U : Type) [Fintype U] (RG : G → Type) (E : Env G RG) (wit : Wits (S := F.S) F.R RG) (owner : F.R.St → U) (p : F.Player RG Prop)
    (q d h n : ℕ), Math.Steady E → wit.Valid → Plays j q d h n p →
    let p' := p.via F.split
    let wit' : Wits (S := F.S) F.R (Two RG F.MoreAns) := fun s => Core.left (wit s)
    |(F.world E).Pr ((do
        let κ ← sample (unif (U → F.z.Key))
        (if keep then Prod.fst <$> p'.serve remember [] else p').via (proving wit' fun x => rekeyed (κ (owner x.1)) x)).via F.route) -
      (F.world E).Pr ((((hashedTells F.faker ⟨fun _ _ => none, fun _ _ _ => none⟩).simulate True p').via wit'.answer).via F.route)| ≤
      F.bound μ n (Core.work (j * q) d h) (crowd q d h n)
end Ciphered
/-- **Coins under a key, and a hashed salt.** Vrf.Select.selection bounds a salt that is used more than μ times. -/
def CipherHides : Prop := ∀ (F : Ciphered) (μ : ℕ), F.Fine → F.blocks < card F.Seed → F.co matches .keyed .. → F.sent = none →
  F.Hides false 1 μ fun q d h n => Core.work q d (h + n + 1) ^ (μ + 1) / card (F.A × F.B) ^ μ
/-- **A short salt that is drawn and sent**, as for a 128-bit cipher key, where A has one element. Salt and coins are drawn at
the first request for a statement. -/
def SentHides : Prop := ∀ (F : Ciphered) (j μ : ℕ), F.Fine → F.blocks < card F.Seed → F.co = .fresh → F.sent.isSome →
  F.Hides true j μ fun _ _ _ n => n.choose (μ + 1) / card (F.A × F.B) ^ μ
/-- In numbers: 128-bit blocks, at most 2^10 hidden blocks, μ ≤ 100, 256-bit commitments, and a salt of 128 + 96 bits
with at most 2^32 blocks, or of 108 bits. -/
def CipherSizes : Prop := ∀ (F : CipherTree) (μ : ℕ), card F.Seed = 2 ^ 128 → F.h ≤ 2 ^ 10 → μ ≤ 100 → card F.B ≤ 2 ^ 108 →
  F.load μ ≤ (2 * μ + 1) / 2 ^ 128 ∧ F.clash μ ≤ 1 / 2 ^ 107 + F.blocks * ((2 * μ + 1) / 2 ^ 128) ∧
  (card (F.A × F.B) ≤ 2 ^ 224 → F.blocks ≤ 2 ^ 32 → 2 ≤ F.nb → 2 ^ 256 ≤ card F.Com → F.classes ≤ 1 / 2 ^ 118) ∧
  ((2 ^ 64 : ℕ).choose 4 : ℝ) / (2 ^ 108) ^ 3 ≤ 1 / 2 ^ 72
end Vrf.Vole
