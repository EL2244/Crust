import Vrf.Vole.Witness.Heap
import Vrf.Vole.AesHide.Witness.Premises
/-! # The premises of completeness hold together -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Gadget
attribute [local irreducible] List.finRange

abbrev z₀ := sizes (2 ^ 48 / 9)
abbrev S₀ := G.lean (Fin 128) (Fin 8) Empty (Bits (Fin 136)) 8 4
abbrev C₀ := digests (S := S₀) rel (leanSpace G (Fin 128) (Fin 8) Empty (Bits (Fin 136)) 8 4 z₀)
abbrev S₁ := G₁.whole (Fin 832) Empty (Bits (Fin 128)) (Bits (Fin 256)) 8 4
abbrev C₁ := digests (S := S₁) rel₁ (wholeSpace G₁ (Fin 832) Empty (Bits (Fin 128)) (Bits (Fin 256)) 8 4 sizes₁ ℕ)
abbrev P₀ := Cipher.sample' 9 112 136
/-- It makes one call beside a side world, and names the statement with its witness. -/
def chooser {Z α : Type} {V : Z → Type} (u : Z) (a : α) : Nizk.World (fun _ : Unit => Bool) V α := .ask (.inr u) fun _ => .ret a
theorem chal_one {G : Gadget} (p : {p : G.Pos // G.lead p.1}) : (1 : G.Chal) ≠ 0 := fun e => one_ne_zero (congrFun e p)

/-- The slim proof at nine trees and 112 bits: all premises and figures, a witness, and a proof that the prover returns. -/
theorem lean_met : (G.Exact ∧ rel.Graded (8 + 1) ∧ Space.Chain.Known C₀ ∧ (Outer.leak (S := S₀) rel).Honest ∧ (Outer.leak (S := S₀) rel).Carries) ∧
    ((ops (2 ^ 48 / 9)).T.Correct (fun _ => True) ∧ (ops (2 ^ 48 / 9)).Plain ∧ Nonempty (Faker (ops (2 ^ 48 / 9)))) ∧
    (Nat.card G.Chal = 2 ^ 112 ∧ z₀.counters = 2 ^ 32 ∧ z₀.num = 2 ^ (112 - 64) / 9 ∧ z₀.den = 2 ^ 64 ∧ Fintype.card z₀.D = 2 ^ 256 ∧
      Trials 112 9 1300) ∧ rel.Holds ((), (), fun _ _ => ()) 1 ∧
    ∃ g π, some π ∈ (fixed g ((ops (2 ^ 48 / 9)).prove ((), (), fun _ _ => ()) 1)).support :=
  have hT : (ops (2 ^ 48 / 9)).T.Correct fun _ => True :=
    leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial
  ⟨⟨Crt.exact_9_112, graded, .inl rfl, honest _⟩, ⟨hT, hashed_plain (Space.Chain.Known.facts (.inl rfl)).1,
      ⟨leanFaker G z₀ C₀ id rfl _ _⟩⟩,
    ⟨(Crt.exact_sets (9, 112) (by decide)).2.2.1, rfl, rfl, rfl, by simp, by decide⟩, holds,
    returns hT (0 : Fin (2 ^ 32)) (by decide) (chal_one ⟨⟨(0 : Fin 9), 0⟩, trivial⟩) ..⟩
/-- The proof on the tree of ref.py, with 11 groups of 2^11 leaves and at most 106 seeds. -/
theorem whole_met : (G₁.Exact ∧ rel₁.Graded (8 + 1) ∧ Space.Chain.Known C₁ ∧ (Outer.leak (S := S₁) rel₁).Honest ∧ (Outer.leak (S := S₁) rel₁).Carries) ∧
    Nonempty (Faker ops₁) ∧ rel₁.Holds ((), (), fun _ _ => ()) 1 ∧
    ∃ g π, some π ∈ (fixed g (ops₁.prove ((), (), fun _ _ => ()) 1)).support :=
  ⟨⟨exact₁.1, graded₁, .inl rfl, honest _⟩, ⟨wholeFaker G₁ sizes₁ _ _ C₁ id rfl _ _⟩, holds₁,
    returns_whole.imp fun _ h => h.imp fun _ h => h.1⟩
/-- The proof with AES trees at the crate's recommended sizes, for a product of two bits. -/
theorem cipher_met : (P₀.G.Exact ∧ P₀.R.Graded (P₀.dm + 1) ∧ (Outer.leak P₀.R).Honest ∧ (Outer.leak P₀.R).Carries ∧ P₀.thr ≤ 2 ^ 64) ∧
    (Nat.card P₀.G.Chal = 2 ^ 112 ∧ P₀.thr = 2 ^ (112 - 64) / 9 ∧ Nonempty (Faker (Cipher.ops P₀))) ∧ P₀.R.Holds ((), (), fun _ _ => ()) 1 ∧
    ∃ g π, some π ∈ (fixed g ((Cipher.ops P₀).prove ((), (), fun _ _ => ()) 1)).support := by
  obtain ⟨-, -, -, -, ex, gr, -⟩ := Cipher.premises_at 9 112 136 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨ex, gr, (honest _).1, (honest _).2, by decide⟩, ⟨(Crt.exact_sets (9, 112) (by decide)).2.2.1, rfl, ⟨Cipher.faker _⟩⟩, fun _ =>
    ⟨fun _ => show algebraMap F2 (Math.Gf 128) 1 + algebraMap F2 _ 1 * algebraMap F2 _ 1 = 0 by simp [CharTwo.add_self_eq_zero], fun _ _ _ => rfl⟩, ?_⟩
  let g : (u : Cipher.Z P₀) → Cipher.V P₀ u := fun
    | .inl (.delta ..) => 1 | .inl _ => Classical.arbitrary _ | .inr (.inl _) => 0 | .inr (.inr _) => 0
  have last (h i) : val g ((Cipher.chain P₀).last h i) = some 1 := by
    simp only [Cipher.chain, val_bind, val_ite, val_map]
    rw [show val g (Cipher.aes256 h i) = 0 from rfl, if_pos (by simp [Cipher.low])]; rfl
  have := val_mem_fixed g ((Cipher.ops P₀).prove ((), (), fun _ _ => ()) 1)
  cases h : val g ((Cipher.ops P₀).prove ((), (), fun _ _ => ()) 1) with
  | some π => exact ⟨g, π, h ▸ this⟩
  | none =>
    simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_none_iff] at h
    exact ((Ops.stuck_of_none Cipher.ops_correct h (0 : Fin (2 ^ 32)) (List.mem_finRange _) 1 (last ..)).elim
      (chal_one ⟨⟨(0 : Fin 9), 0⟩, trivial⟩) (· trivial)).elim
/-- A proof of zeros, with the challenge 1. -/
def zeros : Proof (ops (2 ^ 48 / 9)) := ⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 1, (0 : Fin (2 ^ 32))⟩
/-- The same slim proof as a case of the claims on all shapes, and proofs of the three forms. -/
theorem shapes_met : (∃ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) (short : _), S.Exact ∧ R.Graded (S.dm + 1) ∧
      O.T.Correct short ∧ O.Plain ∧ ∃ x w g π, R.Holds x w ∧ some π ∈ (fixed g (O.prove x w)).support) ∧
    (∃ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (_ : X.Tops ≃ T.Tops)
      (C : Chain R (Pt.Ans (R := R) (X := X)) X.Salt S.First), C.counters = X.counters ∧ 0 < X.counters ∧
      Nonempty (C.D → X.D) ∧ Nonempty T.Open) ∧
    Nonempty (Proof (ops (2 ^ 48 / 9))) ∧ Nonempty (Proof ops₁) ∧ Nonempty (Proof (Cipher.ops P₀)) := by
  obtain ⟨⟨ex, gr, -⟩, ⟨hT, hO, -⟩, -, tr, g, π, h⟩ := lean_met
  obtain ⟨-, -, -, -, π₁, -⟩ := whole_met
  obtain ⟨-, -, -, -, π₂, -⟩ := cipher_met
  exact ⟨⟨S₀, rel, _, _, ops _, _, ex, gr, hT, hO, _, _, g, π, tr, h⟩,
    ⟨S₀, rel, _, (ops (2 ^ 48 / 9)).T, .refl _, C₀, rfl, by decide, ⟨id⟩, ⟨π.opening⟩⟩, ⟨zeros⟩, ⟨π₁⟩, ⟨π₂⟩⟩
/-- On both hashed forms, a player that hashes the salt and names a statement with its witness keeps its count. -/
theorem chooser_met : (∃ x w, (Outer.leak (S := S₀) rel).rel x w ∧ Law.Calls Sum.isRight (chooser (V := Pt.Ans (S := S₀) (R := rel)
      (X := leanSpace G (Fin 128) (Fin 8) Empty (Bits (Fin 136)) 8 4 z₀)) (.salt () ()) (x, w)) 1) ∧
    ∃ x w, (Outer.leak (S := S₁) rel₁).rel x w ∧ Law.Calls Sum.isRight (chooser (V := Pt.Ans (S := S₁) (R := rel₁)
      (X := wholeSpace G₁ (Fin 832) Empty (Bits (Fin 128)) (Bits (Fin 256)) 8 4 sizes₁ ℕ)) (.salt () ()) (x, w)) 1 :=
  ⟨⟨_, _, holds, le_rfl, fun _ => trivial⟩, _, _, holds₁, le_rfl, fun _ => trivial⟩
/-- The slim proof with a threshold of zero has a simulator and a statement with a witness, and no counter passes. -/
theorem stalled_met : (leanSpace G (Fin 128) (Fin 8) Empty (Bits (Fin 136)) 8 4 (sizes 0)).num = 0 ∧ Nonempty (Faker (ops 0)) ∧
    ∃ x w, (Outer.leak (S := S₀) rel).rel x w :=
  ⟨rfl, ⟨leanFaker G (sizes 0) _ id rfl _ _⟩, _, _, holds⟩
end Vrf.Vole.Witness
