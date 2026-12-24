import Vrf.Hash.Audit.Statement.Tree
/-! # The audited table and the audited chain tree (d-hash, section 4 and Theorem 5) -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
/-- What lies under the narrow tree: salted 16-byte secrets, or chains. Addresses have four bytes. -/
inductive Kind | table (h : ℕ) (hh : h ≤ 31) | chains (s : ChainTree.Shape) (hh : s.h ≤ 31)
namespace Kind
abbrev h : Kind → ℕ | table h _ => h | chains s _ => s.h
/-- The hashes from a secret to its head, at most. -/
abbrev L : Kind → ℕ | table .. => 1 | chains s _ => s.L
abbrev Pos (k : Kind) := Fin (2 ^ k.h) × Fin k.L
def first : (k : Kind) → Fin k.L | table .. => 0 | chains s _ => ⟨0, s.hL.1⟩
/-- The bytes of the owner's own salt and of a secret. -/
abbrev own : Kind → ℕ | table .. => 16 | chains .. => 0
theorem own_le (k : Kind) : k.own ≤ 32 := by cases k <;> simp [own]
abbrev size : Kind → ℕ | table .. => 16 | chains .. => 32
abbrev Heads (k : Kind) := Fin (2 ^ k.h) → Node
abbrev Proof (k : Kind) := Str k.size × List Half
/-- The owner's salt, the salt of the audit and the root. -/
abbrev Key (k : Kind) (Salt : Type) := Str k.own × Salt × Half
end Kind
/-- The uses of the hash: those of the chain tree, the narrow tree, and the hash of all heads. -/
inductive Pt (k : Kind) (Salt Msg : Type)
  | wide (p : Point (k.Key Salt) (Str k.size) Msg) | narrow (salt : Salt) (a : Addr) (x : Node) | heads (v : k.Heads)
variable {M : Type → Type _} [Monad M] {X Salt Msg : Type} {k : Kind} (H : Pt k Salt Msg → M Node)
def th (salt : Salt) (a : Addr) (x : Node) : M Half := (cut 16 ·) <$> H (.narrow salt a x)
/-- Two narrow nodes as one input. -/
def join : Half × Half ↪ Node := (Fin.appendEquiv 16 16).toEmbedding
def head : {k : Kind} → (Pt k Salt Msg → M Node) → Str k.own → k.Pos → Str k.size → M Node
  | .table .., H, ρ, p, x => H (.wide (.leaf ρ (ix p.1) x))
  | .chains .., H, _, p, x => walk (fun _ y => H (.wide (.step y))) (p.2 + 1) x
def secret : {k : Kind} → (Pt k Salt Msg → M Node) → Node → k.Pos → M (Str k.size)
  | .table .., H, seed, p => (cut 16 ·) <$> H (.wide (.secret seed (ix p.1)))
  | .chains s _, H, seed, p => H (.wide (.secret seed (ix p.1))) >>= walk (fun _ y => H (.wide (.step y))) (s.L - (p.2 + 1))
/-- The root that a proof implies. -/
def top (ρ : Str k.own) (salt : Salt) (p : k.Pos) (π : k.Proof) : M Half := do
  implied (th H salt) join k.h p.1 (← head H ρ p π.1) π.2
def opens (pk : k.Key Salt) (p : k.Pos) (π : k.Proof) : M Bool :=
  if π.2.length = k.h then do pure (decide ((← top H pk.1 pk.2.1 p π) = pk.2.2)) else pure false
def output (pk : k.Key Salt) (p : k.Pos) (x : Str k.size) (m : Msg) : M Node := H (.wide (.output pk (ix p.1) (ix (p.2 + 1)) x m))
/-- The registrar's work once it has the salt. -/
def audit (ρ : Str k.own) (v : k.Heads) (salt : Salt) : M (k.Key Salt) := (ρ, salt, ·) <$> root (th H salt) join k.h v

variable (e : Pt k Salt Msg ↪ X)
/-- The scheme with an honest owner. `draw` gives the salt from the heads. -/
@[reducible] def scheme (draw : k.Heads → Prog X (Nodes X) Salt) : Scheme X (Nodes X) where
  PK := k.Key Salt
  SK := Node × k.Heads
  In := k.Pos × Msg
  Out := Node
  Proof := k.Proof
  Aux := Unit
  Leak := Unit
  keygen := do
    let seed ← sample (unif Node); let ρ := cut k.own (← oracle e (.wide (.salt seed))) k.own_le
    let v ← each _ fun c => secret (oracle e) seed (c, k.first) >>= head (oracle e) ρ (c, k.first)
    let pk ← draw v >>= audit (oracle e) ρ v; pure (pk, seed, v)
  eval pk s x := do some <$> output (oracle e) pk x.1 (← secret (oracle e) s.1 x.1) x.2
  prove pk s x _ := do
    pure ((some (← secret (oracle e) s.1 x.1, ← path (th (oracle e) pk.2.1) join k.h s.2 x.1.1), ()), s)
  verify pk x π := do if ← opens (oracle e) pk x.1 π then some <$> output (oracle e) pk x.1 π.1 x.2 else pure none
/-- Two proofs for one position. -/
abbrev Fork (k : Kind) := k.Pos × k.Proof × k.Proof
def forked (pk : k.Key Salt) (f : Fork k) : M Prop := do
  let a ← opens H pk f.1 f.2.1; let b ← opens H pk f.1 f.2.2; pure (a ∧ b ∧ f.2.1 ≠ f.2.2)
/-- A verifier of audited keys. -/
abbrev Check (X : Type) (k : Kind) (Salt Msg : Type) := k.Key Salt → k.Pos × Msg → k.Proof → Prog X (Nodes X) (Option Node)
/-- V accepts both proofs on one message, with different outputs. -/
def splits (V : Check X k Salt Msg) (pk : k.Key Salt) (f : Fork k × Msg) : Prog X (Nodes X) Prop := do
  let v ← V pk (f.1.1, f.2) f.1.2.1; let w ← V pk (f.1.1, f.2) f.1.2.2; pure (v ≠ none ∧ w ≠ none ∧ v ≠ w)
/-- The last pair of points that differ on the way to the two heads. -/
def clash (ρ : Str k.own) (f : Fork k) : Prog X (Nodes X) (Pt k Salt Msg × Pt k Salt Msg) :=
  compare (head (logged e) ρ f.1 f.2.1.1) (head (logged e) ρ f.1 f.2.2.1) (.wide (.step 0))

/-! ## The registrar -/
/-- The owner's one message holds its own salt and its heads, and the reply is the salt of the audit. -/
abbrev Desk (X : Type) (k : Kind) (Salt : Type) : X ⊕ Str k.own × k.Heads → Type := Two (Nodes X) fun _ => Salt
abbrev Owner (X : Type) (k : Kind) (Salt : Type) (α : Type := Fork k) := Unit → Prog _ (Desk X k Salt) α
variable [Fintype Salt] [Nonempty Salt] {G α β τ : Type} {RG : G → Type}
/-- Code around an owner. `read` answers the first message, and keeps τ for the last step. -/
def around (ask : X → Prog G RG Node) (read : Str k.own → k.Heads → Prog G RG (Salt × τ)) (none' : β)
    (last : τ → α → Prog G RG β) : Code Unit (Desk X k Salt) α Unit RG β where
  σ := Option (Salt × τ)
  first _ := pure ((), none)
  host | .inl x, s => (·, s) <$> ask x
       | .inr m, s => s.elim ((fun r => (r.1, some r)) <$> read m.1 m.2) fun r => pure (r.1, s)
  last f s := s.elim (pure none') fun r => last r.2 f
/-- The registrar draws the salt from ν after the heads arrive, and `win` judges the owner's last word under the key. -/
def desk (H : Pt k Salt Msg → Prog X (Nodes X) Node) (win : k.Key Salt → α → Prog X (Nodes X) Prop) (ν := unif Salt) :=
  around call (fun ρ v => do let salt ← sample ν; (salt, ·) <$> audit H ρ v salt) False win
/-- **A fork of an audited key.** -/
def forks (H : Pt k Salt Msg → Prog X (Nodes X) Node) (E : Env X (Nodes X)) (A : Owner X k Salt) (ν := unif Salt) : ℝ :=
  E.Pr ((desk H (forked H) ν).run A ())
/-- The reduction to collisions draws the salt itself. -/
def toCollision := around (k := k) call (fun ρ _ => (·, ρ) <$> sample (unif Salt)) (.wide (.step 0), .wide (.step 0)) (clash e)
/-- The last point of a list that is a narrow point and no target. -/
def stray (targets : List (Addr × Node)) (l : List (Pt k Salt Msg)) : Option (Addr × Node) :=
  (l.filterMap fun | .narrow _ a x => if (a, x) ∈ targets then none else some (a, x) | _ => none).getLast?
/-- A reduction to SM-TCR asks for the nodes of the tree as targets and then for the salt. It follows the proofs in the
owner's last word, and names the highest input that the registrar did not hash, in the first accepted proof that has one. -/
def follows {n : ℕ} (proofs : α → Fin n → k.Pos × k.Proof) :
    Code Unit (Desk X k Salt) α Unit (Two (Nodes X) (Move.Reply (T := Addr) (In := Node) Salt Half)) (Addr × Node) :=
  let ask (a : Addr) (x : Node) : StateT (List (Addr × Node)) (Prog _ (Two (Nodes X) (Move.Reply Salt Half))) Half :=
    fun l => (fun y : Option Half => (y.getD 0, (a, x) :: l)) <$> right (call (R := Move.Reply Salt Half) (.target a x))
  around (fun x => left (call x)) (fun ρ v => do
      let r ← root ask join k.h v []; let salt ← right (call (R := Move.Reply Salt Half) .reveal); pure (salt, ρ, salt, r))
    (0, 0) fun (ρ, salt, r, targets) f => left do
      let a ← each n fun j => let π := proofs f j; (fun t => if t.1 = r ∧ π.2.2.length = k.h then stray targets t.2 else none) <$>
        top (logged e) ρ salt π.1 (π.2.1, π.2.2.take k.h) []
      pure (((List.ofFn a).findSome? id).getD (0, 0))
/-- The reduction for a fork. -/
def toTarget := follows e fun f : Fork k => ![(f.1, f.2.1), (f.1, f.2.2)]
end Vrf.Hash.Audit
