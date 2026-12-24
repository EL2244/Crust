import Vrf.Ring.Quantum.Statement.Games
import Vrf.Ring.Cipher.Statement.Suite
import Vrf.Vole.Statement.QuantumHide
/-! # The simulator with tests, on the code's calls

It runs `Vole.Ops.keep` on the code's oracles and keeps a page for each proof. A page fixes the bits of work and the challenge
of every counter at the proof's last digest. A query for a label under the proof's salt is a guess at the witness. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal Vrf.Nizk
namespace Setup
variable (S : Setup) (X M : Type)
/-- What the simulator keeps of a proof. -/
abbrev Page := (S.whole X M).ops.Kept (S.whole X M).faker
/-- One entry for each simulated proof, with its number, the newest first. -/
abbrev Book := List (ℕ × Option (S.Page X M))
variable {S X M} {ℓ : S.Lanes}
/-- The string that the prover commits to. -/
def string (s : S.St X M) (w : KeyBits × Fin S.N) : Vole.Bits (S.whole X M).S.Wit :=
  Sum.elim 0 (Wires.honest s.2.1 s.2.2 w.1.key (S.digits w.2)).write
/-- The bits of work and the challenge that a page fixes. -/
def Page.sets (m : S.Page X M) : (b : S.Hash ℓ X M) → Option b.Read
  | .rest ⟨.grind h i, _⟩ => if h = m.v.h then some (m.plan i) else none
  | _ => none
/-- A label under the page's salt, less the verifier's label, is a guess at the string. -/
def Page.guess (m : S.Page X M) : S.Hash ℓ X M → Option (Vole.Bits (Wire S.c))
  | .rest ⟨.label σ t k l, _⟩ => if σ = m.σ ∧ t = (S.whole X M).X.tag fun i j => (m.v.t i j).1 then some (l + m.v.lab k) else none
  | _ => none
/-- The hash of the label that the verifier lacks, if δ is the string of w. -/
def Page.tell (m : S.Page X M) (δ : Vole.Bits (Wire S.c)) (w : KeyBits × Fin S.N) : (b : S.Hash ℓ X M) → Option b.Read
  | .rest ⟨.label _ _ k _, _⟩ => if string m.x.1 w ∘ .inr = δ then some ((m.unseen (string m.x.1 w)).2.2 k) else none
  | _ => none
variable (u : S.Outputs ℓ X M)
/-- The code's hashes, and the test. -/
abbrev Tested : (S.blocks ℓ X M u).Call ⊕ ℕ × KeyBits → Type := Two (S.blocks ℓ X M u).Ans fun _ => Option (KeyBits × Fin S.N)
/-- The oracle's answer, in which the bits that are read give `a`. The spare bits stay. -/
def patch (y : (S.blocks ℓ X M u).Call) : Option y.1.Read → Prog _ (Tested u) ((S.blocks ℓ X M u).Ans y)
  | none => call (R := Tested u) (.inl y)
  | some a => (fun t => (u.split y.1).symm (a, (u.split y.1 t).2) y.2) <$> each y.1.calls fun j => call (R := Tested u) (.inl ⟨y.1, j⟩)
/-- A query gets a fixed answer, or the hidden one after a right guess, or the oracle's. -/
def Book.query (l : S.Book X M) (y : (S.blocks ℓ X M u).Call) : Prog _ (Tested u) ((S.blocks ℓ X M u).Ans y) :=
  match l.findSome? fun p => p.2.bind fun m => (m.guess y.1).map (m, ·, p.1) with
  | none => patch u y (l.findSome? (·.2.bind (·.sets y.1)))
  | some (m, δ, n) => do patch u y ((← call (R := Tested u) (.inr (n, S.keyBits δ))).bind (m.tell δ · y.1))
/-- A proof, with the bits of work that its page fixes, on oracles that `run` computes. -/
def Book.add {Z : Type} {R : Z → Type} (run : (z : S.Hash ℓ X M) → Prog Z R ((S.digests ℓ X M).Ans z)) (s : S.St X M) (l : S.Book X M) :
    Prog Z R (Option (Proof (S.whole X M).ops × ℕ) × S.Book X M) :=
  (fun m => (m.map fun m => (m.proof, (m.plan m.i).1.val), (l.length, m) :: l)) <$>
    (((S.whole X M).ops.keep (S.whole X M).faker (s, (), fun _ _ => ())).via (S.digests ℓ X M).run).via run
variable [Fintype X] (W₀ : Ideal.World)
/-- **The simulator on hashed trees.** -/
def told : (S.called ℓ X M W₀ u).Told := ⟨S.Book X M, [], Book.query u, Book.add (S.blocks ℓ X M u).run⟩
/-- **The simulator in the suite Aes.** The ciphers answer as they are. -/
def Aes.told (a : S.Aes X M) : (a.scheme u W₀).Told where
  τ := S.Book X M
  start := []
  query l
    | .inl y => (l.query u y).via fun
      | .inl y => call (R := (a.scheme u W₀).Probe) (.inl (.inl y)) | .inr p => call (R := (a.scheme u W₀).Probe) (.inr p)
    | .inr c => call (R := (a.scheme u W₀).Probe) (.inl (.inr c))
  simulate := Book.add (a.run u)
end Setup

/-- Both simulators answer a query with one test and one call at most, and with no draw. -/
def ToldLifts : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M),
  (Setup.told u W₀).Lifts ∧ ∀ a : S.Aes X M, (a.told u W₀).Lifts

end Vrf.Ring
