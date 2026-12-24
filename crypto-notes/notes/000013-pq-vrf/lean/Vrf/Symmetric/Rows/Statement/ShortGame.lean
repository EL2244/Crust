import Vrf.Symmetric.Rows.Statement.Quantum
import Vrf.Symmetric.Rows.Statement.Short
/-! # Ascon's 128-bit form against quantum queries, on an ideal permutation (designs/d-symmetric/proofs.md, section 8) -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Ascon128
open Common hiding right
open Nizk (rom)
open AsconVrf (Calling putHom)
variable {In Z : Type} {V : Z → Type}

theorem key_add (a b : Blk) : key (a + b) = key a + key b :=
  have w (n) : wire (a + b) n = wire a n + wire b n := by unfold wire; split_ifs <;> simp
  Prod.ext (funext fun _ => w _) (funext fun _ => w _)
/-- The 128-bit form with its permutation as an oracle, beside the proof's hashes: the value at h is P(h + (0, k, 0, 0)) + Λ(0, 0, 0, k). -/
@[reducible] def shortBeside (In : Type) (V : Z → Type) : Ideal.Mode (Z := Hash In) (fun _ => Block) V Blk :=
  let inn : Blk →+ Block := (putHom 1).comp (.mk' key key_add)
  let out : Blk →+ Block := ((AddMonoidHom.mk' Ascon.lin Ascon.lin_add).comp (putHom 3)).comp (.mk' key key_add)
  { X := Block, Key := Blk, S := Blk, R := Block, In := In, inn := inn, out := out, offset := id
    seedAt := .inl, inputAt := fun pk x => .inr (pk, x), block := fun _ v => v, counts := fun _ => true
    commit := fun s k => .ask (.inl (.inl (.inl s))) fun c : Block => .ask (.inr (true, c + inn k)) fun y : Block => .ret (y + out k)
    target := fun pk => pure fun k => pk.2 - out k }
/-- The reduction to the telling game, with the calls of the permutation passed on. -/
def passedOn {G : Type} {RG : G → Type} (D : Told RG V) {Y : Type} (μ : PMF Y) (A : Calling (D.outputs Y)) : Calling D.F.keyed.tested :=
  (passing _ D.teller).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)
/-- The same player in the game of the mode. -/
def inMode (B : Calling ((short In).frame V).keyed.tested) : (shortBeside In V).keyed.tested.Player Prop := fun pk => (B pk).via fun
  | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr m) => right (call m)
/-- The telling game of B₀ is that of B at Ascon's permutation. B has these counts in the game of the mode, with its calls of P,
so the bounds for an ideal permutation hold. -/
def ShortLands (ν : (z : Z) → PMF (V z)) (B₀ : ((short In).frame V).keyed.tested.Player Prop) (B : Calling ((short In).frame V).keyed.tested)
    (q d h n : ℕ) : Prop :=
  let E := rom (.random fun _ : Hash In => unif Block) ν; let M := shortBeside In V; let W' := work q d (h + 2 * n + 3 : ℕ)
  let ideal := M.keyed.telling (M.world (fun _ => unif _) (.random ν)) (unif _) (unif _) (inMode B)
  ((short In).frame V).keyed.telling E (unif _) (unif _) B₀ =
    M.keyed.telling (beside E (.fixed (both Ascon.P))) (unif _) (unif _) (inMode B) ∧
  Ideal.Mode.Budget (inMode B) q d h q d (h + 2 * n + 1) n ∧
  ideal ≤ min (Ideal.split q d h n (2 / 2 ^ 128) (1 / 2 ^ 128)) (Ideal.rounds q d h n (2 / 2 ^ 128) (1 / 2 ^ 128)) +
    (n.choose 2 / 2 ^ 192 + W' ^ 3 / 2 ^ 384 + W' ^ 2 / 2 ^ 320) ∧
  ∀ W : ℝ, n ≤ 2 ^ 64 → work q (max d (n + 1)) h ≤ W → W' ≤ W → W ≤ 2 ^ 128 → ideal ≤ √(16 * W / 2 ^ 128) + (W / 2 ^ 128) ^ 3 + 1 / 2 ^ 61
/-- **The 128-bit form:** a player that calls the permutation in superposition meets the counts of QuantumSecret when it computes
Ascon's, and the reduction of that theorem passes its calls on to the game for an ideal permutation. -/
def ShortGame : Prop := ∀ (In : Type) Γ C e c z co sa H dg n₀ y₀, (short In).Exact C (Size.dm e + 1) →
  let D := (short In).told Γ C e c z co sa H dg n₀ y₀
  ∀ (Y : Type) (μ : PMF Y) (A : Calling (D.outputs Y)) q d h n, A.Meets q d h n →
    ((∀ k, Counted Sum.isLeft Sum.isLeft 1 q d h (A.real k)) ∧ Sends Sum.isLeft A.real n) ∧
    ShortLands Pt.law (D.reduce μ A.real) (passedOn D μ A) q d h n
end Vrf.Symmetric.Rows
