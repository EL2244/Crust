import Vrf.Vole.AesHide.Statement.Quantum
import Vrf.Vole.AesHide.Statement.Meaning
/-! # What QuantumHides needs: its premises hold together, and the veil and the trials cannot go -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
variable {P : Params}
abbrev Lone (P : Params) := Asker (fun _ : Empty => Unit) (V P) P.St Unit (Proof (ops P))
/-- The statement s has the witness w, and no other has one. -/
def only (s : P.St) (w : Bits P.S.Wit) : Wits (S := P.S) P.R fun _ : Empty => Unit :=
  fun s' => pure (if s' = s then some (w, (say s).2) else none)
def loneHash (z : Z P) : Lone P (V P z) := call (R := Ask.Reply _ (V P) (Proof (ops P))) (Ask.hash z)
def loneAsk (s : P.St) : Lone P (Option (Proof (ops P))) := call (R := Ask.Reply _ (V P) (Proof (ops P))) (Ask.prove s ())
/-- It hashes the salt before and after its request, and compares. -/
def twice (s : P.St) : Lone P Prop := do
  let a ← loneHash (.inl (.salt s)); let _ ← loneAsk s; let b ← loneHash (.inl (.salt s)); pure (a = b)
/-- It knows the witness, hashes the coins again, and compares the top of tree i with the opening. -/
def again (s : P.St) (w : Bits P.S.Wit) (i : Fin P.G.τ) : Lone P Prop := do
  let π ← loneAsk s
  let σ ← loneHash (.inl (.salt s)); let κ ← loneHash (.inl (.coins σ (w ∘ .inl)))
  let a : Blk ← loneHash (.inr (.inr (κ, true, num i)))
  pure (∀ x ∈ π, (x.opening : P.G.Pos → Blk) ⟨i, 0⟩ = a ∨ (x.opening : P.G.Pos → Blk) ⟨i, 0⟩ = a + w ∘ .inl)
/-- Replies in which each test and check fails. -/
def refusing {G : Type} {RG : G → Type} (wit : Wits (S := P.S) P.R RG) : (c : Probes P G) → World RG (V P) (Replies P RG c)
  | .inl (.test ..) => pure none
  | .inr _ => pure none
  | c => replies wit c

/-- The premises hold together at the crate's three sets, for a player with two queries and one request. -/
def QuantumPremises : Prop := ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ P : Params,
  P.G = Crt.even x.1 x.2.1 ∧ P.c = x.2.2 ∧ Nonempty (Fintype (Pt P)) ∧ Nonempty (Fintype P.St) ∧ P.Ok ∧ P.G.Exact ∧
  P.R.Graded (P.dm + 1) ∧ Math.Steady Env.closed ∧ ∃ s w, (only s w).Valid ∧
    (∀ s', Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (only s w s')) ∧ Plays 1 1 1 2 1 (twice (P := P) s)
/-- **The veil is needed.** Without it two calls for the salt agree in the real world, and seldom beside the simulator. -/
def Unveiled : Prop := ∀ (P : Params) [Fintype (Pt P)] (ν : ℕ) s w,
  (alone P).Pr ((twice s).via (proving (only s w) (ops P).prove)) = 1 ∧
  (alone P).Pr ((simulate ν (twice s)).via (replies (only s w))) ≤ 1 / 2 ^ 256
/-- **The trials are needed.** If they all fail, a player that knows the witness tells the worlds apart with three queries. -/
def Untried : Prop := ∀ (P : Params) [Fintype (Pt P)] [Fintype P.St] (ν : ℕ) s w i, 0 < ν →
  (alone P).Pr ((veiled (again s w i)).via (proving (only s w) (ops P).prove)) = 1 ∧
  (alone P).Pr ((simulate ν (again s w i)).via (refusing (only s w))) ≤ (faker P).stuck + 2 / 2 ^ 128
/-- On each table, the veil answers a call for the salt by a uniform string before the request, and by the oracle after it. -/
def VeilPins : Prop := ∀ (P : Params) [Fintype P.St] (s : P.St) (g : (c : Ask Empty (Z P) P.St Unit) → c.Reply (fun _ => Unit) (V P) (Proof (ops P))),
  fixed g (veiled (loneHash (.inl (.salt s)))) = unif Dg ∧
  fixed g (veiled (loneAsk s >>= fun _ => loneHash (.inl (.salt s)))) = .pure (g (.hash (.inl (.salt s))))
/-- The types in the statements have members. -/
def QuantumInhabited : Prop := ∀ P : Params, Nonempty (Lot P) ∧ Nonempty (Shelf P) ∧
  (∀ (G : Type) (RG : G → Type), Nonempty (Wits (S := P.S) P.R RG)) ∧ (P.St → Nonempty (Kept P) ∧ Nonempty (Trial P))
end Vrf.Vole.Cipher
