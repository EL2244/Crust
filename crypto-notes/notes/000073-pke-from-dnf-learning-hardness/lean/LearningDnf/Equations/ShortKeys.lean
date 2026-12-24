import CircuitMinimization.Sums.Generator
import Foundations.Math.Sizes
import Foundations.Program.Closure
import LearningDnf.Background.Basic

/-! # Generators whose short key is a list of pointers

A solver for the hint problem needs a pseudorandom generator as a tool. Both of ours apply a small branching program to
lookups. -/

noncomputable section
namespace LearningDnf.Equations
open Pke Finset
open CircuitMinimization (Generator)

/-- The key is a list of pointers indexed by I. Each output has its own tables, indexed by J, looks each of them up at one
of the pointers, and applies Φ to the results. -/
theorem generator_of_lookups {Ω I J Q : Type} [Finite Ω] [Nonempty Ω] [Fintype I] [Fintype J] [Fintype Q] {b lam y L : ℕ}
    (pointer : Ω → I → Q) (table : Ω → Fin (2 ^ L) → J → Q → F2) (which : J → I) {Φ : (J → F2) → F2} (program : HasProg Φ y)
    (random : PseudorandomGiven (2 ^ L) (1 / 2 ^ L) table fun ω r => Φ fun j => table ω r j (pointer ω (which j)))
    (hQ : Fintype.card Q ≤ 2 ^ b) (hI : Fintype.card I * b ≤ lam) (two : 2 ≤ y) (hJ : Fintype.card J ≤ y) (hb : 2 ^ b ≤ y)
    (hlam : lam ≤ y) : Nonempty (Generator lam (y ^ 20) L) := by
  classical
  have b_le := Nat.lt_two_pow_self.le.trans hb
  obtain ⟨code⟩ : Nonempty (Q ↪ V b) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  obtain ⟨slot⟩ : Nonempty (I × Fin b ↪ Fin lam) := Function.Embedding.nonempty_of_card_le (by simpa using hI)
  replace hQ := hQ.trans hb
  obtain ⟨cell⟩ : Nonempty (J × Q ↪ Fin (y ^ 20)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin]; monomial_bound two)
  let lookups (p : (I → V b) × (J → Q → F2)) (j : J) : F2 := ∑ q, (if p.1 (which j) = code q then 1 else 0) * p.2 j q
  have each : HasProgs lookups (Fintype.card Q * (len (V b) + 1) + 1) := fun j =>
    HasProg.sum_const univ fun q _ => (HasProg.eqTest (f := fun p : (I → V b) × (J → Q → F2) => p.1 (which j.1))
      (g := fun _ => code q) (by fun_prop) (by fun_prop)).mul
      (IsAffine.hasProg (f := fun p : (I → V b) × (J → Q → F2) => p.2 j.1 q) (by fun_prop))
  have whole : HasProg (fun p => Φ (lookups p)) (y ^ 6) := (program.subst each).mono (by
    simp only [len_fun, len_F2, Fintype.card_fin]; monomial_bound two)
  let unpack (p : V lam × V (y ^ 20)) : (I → V b) × (J → Q → F2) := (fun i x => p.1 (slot (i, x)), fun j q => p.2 (cell (j, q)))
  have wires : IsProj unpack := by fun_prop
  let pack (S : Fin (2 ^ L) → J → Q → F2) (r : Fin (2 ^ L)) : V (y ^ 20) := Function.extend cell (fun p => S r p.1 p.2) 0
  refine ⟨.of Ω, fun ω => Function.extend slot (fun p => code (pointer ω p.1) p.2) 0, fun ω => pack (table ω),
    fun _ p => Φ (lookups (unpack p)), fun _ => (whole.hasCirc.comp_proj wires).mono ?_,
    fun _ _ => (whole.comp_affine wires.isAffine).mono (Nat.pow_le_pow_right (by omega) (by decide)), ?_⟩
  · simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    replace hI := hI.trans hlam
    generalize Fintype.card I * b = bits at hI
    monomial_bound two
  · have looked (ω r) : lookups (unpack (Function.extend slot (fun p => code (pointer ω p.1) p.2) 0, pack (table ω) r)) =
        fun j => table ω r j (pointer ω (which j)) := funext fun j => by
      simp only [lookups, unpack, pack, slot.injective.extend_apply, cell.injective.extend_apply]
      simp
    have packed : IsProj pack := .pi fun r => .extend _ (by fun_prop) (.const _)
    simp only [looked]
    have shown := Indist.map_proj random (f := fun p => (pack p.1, p.2)) ((packed.comp IsProj.id.fst).prodMk IsProj.id.snd)
    rw [law_map, law_map] at shown
    exact shown

end LearningDnf.Equations
