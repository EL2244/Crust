import QuantumIdealCipher.Oracles.Soundness.Tracking

/-! # A computation whose queries the compressed oracle answers

`Compresses t U T` says that `T` behaves like the computation `U` with its `t` queries answered by the compressed
oracle, and that the same is true when both are run backwards. The rules of this file build up such computations from
unitaries, products and direct sums. -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset Matrix Shared.Quantum
open scoped Kronecker
variable {σ : Shape} {s n t t' : ℕ} {R R' : Type} [Fintype R] [Fintype R'] [DecidableEq R] [DecidableEq R']

/-- A direct sum of unitaries is unitary. -/
theorem isUnitary_of_blocks {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {U : Op R} {V : ∀ a, Op (B a)} {ι : ∀ a, B a → R} (partition : ∀ f : R → ℝ, ∑ r, f r = ∑ a, ∑ b, f (ι a b))
    (blocks : ∀ a, ActsOn U (ι a) (V a)) (unitary : ∀ a, IsUnitary (V a)) : IsUnitary U := by
  refine isIsometry_of_normSq fun ψ => ?_
  simp only [normSq, partition, blocks _ ψ]
  exact sum_congr rfl fun a _ => (unitary a).normSq_mulVec _

/-- `T` is the unitary computation `U` with its `t` queries answered by the compressed oracle. -/
structure Compresses (t : ℕ) (U : Oracle σ (Word n) → Op R) (T : Op (R × Memory σ s n)) : Prop where
  unitary : ∀ O, IsUnitary (U O)
  unitary' : IsUnitary T
  forwards : Tracks t U T
  backwards : Tracks t (fun O => (U O)ᴴ) Tᴴ

namespace Compresses
variable {U U' : Oracle σ (Word n) → Op R} {T T' : Op (R × Memory σ s n)}

theorem const {V : Op R} (hV : IsUnitary V) (t : ℕ) : Compresses t (fun _ => V) (V ⊗ₖ (1 : Op (Memory σ s n))) where
  unitary _ := hV
  unitary' := hV.kronecker isUnitary_one
  forwards := .const hV t
  backwards := by
    rw [conjTranspose_kronecker, conjTranspose_one]
    exact .const hV.conjTranspose t

theorem one (t : ℕ) : Compresses t (fun _ => (1 : Op R)) (1 : Op (R × Memory σ s n)) :=
  one_kronecker_one (α := ℂ) (m := R) (n := Memory σ s n) ▸ const isUnitary_one t

theorem mul (h' : Compresses t' U' T') (h : Compresses t U T) : Compresses (t' + t) (fun O => U' O * U O) (T' * T) where
  unitary O := IsIsometry.mul (h'.unitary O) (h.unitary O)
  unitary' := IsIsometry.mul h'.unitary' h.unitary'
  forwards := h'.forwards.mul h.forwards
  backwards := by simpa only [conjTranspose_mul, add_comm] using h.backwards.mul h'.backwards

theorem mono (h : Compresses t U T) (le : t ≤ t') : Compresses t' U T := by
  simpa only [Matrix.one_mul, Nat.sub_add_cancel le] using (one (t' - t)).mul h

/-- A direct sum. -/
theorem sum {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] (e : (Σ a, B a) ≃ R)
    {V : ∀ a, Oracle σ (Word n) → Op (B a)} {S : ∀ a, Op (B a × Memory σ s n)} (h : ∀ a, Compresses t (V a) (S a))
    (hU : ∀ a O, ActsOn (U O) (fun b => e ⟨a, b⟩) (V a O)) (hT : ∀ a, ActsOn T (fun p => (e ⟨a, p.1⟩, p.2)) (S a)) :
    Compresses t U T := by
  have partition (f : R → ℝ) : ∑ r, f r = ∑ a, ∑ b, f (e ⟨a, b⟩) := by rw [← e.sum_comp, Fintype.sum_sigma]
  have unitary (O) : IsUnitary (U O) := isUnitary_of_blocks partition (hU · O) fun a => (h a).unitary O
  have unitary' : IsUnitary T := by
    refine isUnitary_of_blocks (fun f => ?_) hT fun a => (h a).unitary'
    rw [Fintype.sum_prod_type, partition]
    exact sum_congr rfl fun a _ => (Fintype.sum_prod_type fun p : B a × _ => f (e ⟨a, p.1⟩, p.2)).symm
  refine ⟨unitary, unitary', .sum e (fun a => (h a).forwards) hU hT, .sum e (fun a => (h a).backwards) ?_ ?_⟩
  · exact fun a O => (hU a O).conjTranspose (unitary O) ((h a).unitary O)
  · exact fun a => (hT a).conjTranspose unitary' (h a).unitary'

/-- A computation on part of the register, controlled by the rest. -/
theorem controlled {A : Type} [Fintype A] (e : A × R' ≃ R) {V : A → Oracle σ (Word n) → Op R'}
    {S : A → Op (R' × Memory σ s n)} (h : ∀ a, Compresses t (V a) (S a))
    (hU : ∀ a O, ActsOn (U O) (fun b => e (a, b)) (V a O)) (hT : ∀ a, ActsOn T (fun p => (e (a, p.1), p.2)) (S a)) :
    Compresses t U T :=
  sum ((Equiv.sigmaEquivProd A R').trans e) h hU hT

/-- One of two computations, according to which half of the register is in use. -/
theorem either {R'' : Type} [Fintype R''] [DecidableEq R''] (e : R' ⊕ R'' ≃ R) {V : Oracle σ (Word n) → Op R'}
    {V' : Oracle σ (Word n) → Op R''} {S : Op (R' × Memory σ s n)} {S' : Op (R'' × Memory σ s n)}
    (h : Compresses t V S) (h' : Compresses t V' S')
    (hU : ∀ O, ActsOn (U O) (fun b => e (.inl b)) (V O)) (hU' : ∀ O, ActsOn (U O) (fun b => e (.inr b)) (V' O))
    (hT : ActsOn T (fun p => (e (.inl p.1), p.2)) S) (hT' : ActsOn T (fun p => (e (.inr p.1), p.2)) S') :
    Compresses t U T := by
  let _ : ∀ b, Fintype (bif b then R'' else R') | false => ‹Fintype R'› | true => ‹Fintype R''›
  let _ : ∀ b, DecidableEq (bif b then R'' else R') | false => ‹DecidableEq R'› | true => ‹DecidableEq R''›
  refine sum ((Equiv.sumEquivSigmaBool R' R'').symm.trans e) (V := fun | false => V | true => V')
    (S := fun | false => S | true => S') ?_ ?_ ?_
  · exact Bool.forall_bool.2 ⟨h, h'⟩
  · exact Bool.forall_bool.2 ⟨hU, hU'⟩
  · exact Bool.forall_bool.2 ⟨hT, hT'⟩

end Compresses
end QuantumIdealCipher.Compressed
