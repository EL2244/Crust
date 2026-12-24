import Vrf.Transparency.Statement.Simulator
import Vrf.Transparency.Statement.Ideal
import Vrf.Transparency.Statement.IdealCipher
/-! # Lemma 2 for an ideal permutation and an ideal cipher

The server may call `P` or the cipher in both directions, and programs only the hash. -/
noncomputable section
namespace Vrf.Transparency.Theft
open Classical Common Vrf.Core Fintype Function
variable {K B : Type}
/-- The permutation whose values and inverses stand in a table. -/
def permOf (g : Bool × B → B) : Equiv.Perm B :=
  if h : LeftInverse (g ⟨false, ·⟩) (g ⟨true, ·⟩) ∧ RightInverse (g ⟨false, ·⟩) (g ⟨true, ·⟩) then ⟨_, _, h.1, h.2⟩ else 1
/-- The tables of a uniform permutation, and of a uniform cipher. -/
def idealP (B : Type) [Fintype B] : PMF (Table fun _ : Bool × B => B) := (unif (Equiv.Perm B)).map both
def idealE (K B : Type) [Fintype K] [Fintype B] : PMF (Table fun _ : K × Bool × B => B) :=
  (unif (K → Equiv.Perm B)).map fun E z => both (E z.1) z.2
/-- A simulator that makes at most `m` calls before the theft and `n` at it. -/
def Server.Simulates {Q Z : Type} {R : Q → Type} {V : Z → Type} {S : Labelling R V} (A : Server S) (x : Bool → S.X) (m n : ℕ) : Prop :=
  A.Blind ∧ (A.look x >>= fun r => A.insert (x false) r.2.2).Calls (fun _ => true) m ∧ ∀ u s, (A.steal u s).Calls (fun _ => true) n

/-- **No simulator for an ideal `P`,** with keys of 128 or 136 bits. -/
def NoSimulator : Prop := ∀ (K Seed X F : Type) [Field F] [Fintype F] [AddCommGroup K] [Fintype K] (inn out : K →+ F)
    (A : Server (alternating K Seed X (R := fun _ : Bool × F => F) fun g => Ideal.keyed inn out (permOf g))) x (m n : ℕ),
  A.Simulates x m n → m + 2 * n + 2 ≤ 2 ^ 319 →
  (Ideal.Sized 128 inn out → A.passes x (idealP F) ≤ 1 / 2 + (m + 2 * n + 2) ^ 2 / 2 ^ 321) ∧
  (Ideal.Sized 136 inn out → A.passes x (idealP F) ≤ 1 / 2 + (m + 2 * n + 2) ^ 2 / 2 ^ 313)
/-- **No simulator for an ideal cipher** on blocks of 128 bits. -/
def NoSimulatorBlock : Prop := ∀ (K Seed X B : Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] (p : Block.Padding X B)
    (A : Server (block K Seed X (R := fun _ : K × Bool × B => B) (fun g k => permOf fun z => g (k, z)) p.pad p.r₀ p.r₁)) x (m n : ℕ),
  A.Simulates x m n → card B = 2 ^ 128 → m + 2 * n + 3 ≤ 2 ^ 120 →
  A.passes x (idealE K B) ≤ 1 / 2 + 1.01 * (m + 2 * n + 2) ^ 2 / 2 ^ 257
end Vrf.Transparency.Theft
