import RefutingSat.Encryption.Hybrids

/-!
# Sparse polynomials as sums of juntas

A junta is any function of a constant number of the variables. Our sparse polynomials of constant degree are short sums
of juntas. There are only polynomially many juntas, so a circuit can do anything with one by a table.
-/

noncomputable section
namespace RefutingSat
open Complexity Finset

/-- A function that reads the variables `V` at positions that are indexed by `K`. -/
structure Junta (K V : Type) where
  reads : K → V
  table : (K → F2) → F2

variable {K V T X α : Type} [Fintype K] [Fintype V] [Fintype T] [Bits X] {N d : ℕ}

/-- The number of juntas that read `k` out of `n` variables. -/
def juntaCount (k n : ℕ) : ℕ := n ^ k * 2 ^ 2 ^ k

theorem juntaCount_mono {k k' n : ℕ} (pos : 0 < n) (le : k ≤ k') : juntaCount k n ≤ juntaCount k' n :=
  Nat.mul_le_mul (Nat.pow_le_pow_right pos le) (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

namespace Junta
open Classical

def eval (j : Junta K V) (x : V → F2) : F2 := j.table fun k => x (j.reads k)

def equivProd : (K → V) × ((K → F2) → F2) ≃ Junta K V :=
  ⟨fun p => ⟨p.1, p.2⟩, fun j => (j.reads, j.table), fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Junta K V) := .ofEquiv _ equivProd

/-- A circuit has one wire for each junta. -/
instance : Bits (Junta K V) := ⟨Junta K V, fun i j => truth (j = i)⟩

instance : Faithful (Junta K V) :=
  ⟨fun _ j h => truth_eq_one.1 ((congrFun h j).trans (truth_eq_one.2 rfl))⟩

theorem card_eq : Fintype.card (Junta K V) = juntaCount (Fintype.card K) (Fintype.card V) := by
  simp [← Fintype.card_congr (equivProd (K := K) (V := V)), juntaCount]

theorem len_eq : len (Junta K V) = juntaCount (Fintype.card K) (Fintype.card V) :=
  (Nat.card_eq_fintype_card (α := Junta K V)).trans card_eq

end Junta

theorem Easy.junta {f : X → Junta K V} (h : IsProj f) (few : juntaCount (Fintype.card K) (Fintype.card V) ≤ N) :
    Easy N d f :=
  .proj h (by rw [Junta.card_eq]; omega) (by rw [Junta.len_eq]; omega)

/-- A constant number of easy quantities is one easy quantity. -/
theorem Easy.tuple {f : K → X → α} (h : ∀ k, Easy N d (f k)) : Easy N (d + Fintype.card K) fun x k => f k x := by
  have numbered (n) (f : Fin n → X → α) (h : ∀ k, Easy N d (f k)) : Easy N (d + n) fun x k => f k x := by
    induction n with
    | zero => exact (Easy.const Fin.elim0).congr fun _ => funext fun k => k.elim0
    | succ n ih =>
      exact (((h 0).mono (d := d + n)).map₂ (ih _ fun k => h k.succ) fun a t => (Fin.cons a t : Fin (n + 1) → α)).congr
        fun x => (Fin.cons_self_tail fun k => f k x).symm
  exact ((numbered _ _ fun i => h ((Fintype.equivFin K).symm i)).map fun t k => t (Fintype.equivFin K k)).congr
    fun x => by simp

/-- The values of a family of sums of juntas. -/
def values {Out : Type} (F : Out → T → Junta K V) (x : V → F2) (a : Out) : F2 := ∑ t, (F a t).eval x

/-! ## A function of sums is a sum of functions

This one identity gives both the composition of sparse polynomials and the sharing lemma. -/

variable [Nonempty T]

open Classical in
/-- The part of `f` that takes, from its argument number `k`, only the summand `choice k`. -/
def part (f : (K → F2) → F2) (choice : K → T) (u : K → F2) : F2 :=
  ∑ w, f w * ∏ k, (u k + if choice k = Classical.arbitrary T then w k + 1 else 0)

/-- A function of sums is the sum of its parts. -/
theorem sum_part [DecidableEq K] (f : (K → F2) → F2) (a : K → T → F2) :
    ∑ choice : K → T, part f choice (fun k => a k (choice k)) = f fun k => ∑ t, a k t := by
  classical
  have expand (w : K → F2) :
      ∑ choice : K → T, ∏ k, (a k (choice k) + if choice k = Classical.arbitrary T then w k + 1 else 0) =
        if (fun k => ∑ t, a k t) = w then 1 else 0 := by
    rw [← F2.prod_add_add_one, ← Fintype.prod_sum fun k t => a k t + if t = Classical.arbitrary T then w k + 1 else 0]
    simp [sum_add_distrib, add_assoc]
  unfold part
  rw [sum_comm]
  simp [← mul_sum, expand]

/-- **Sharing,** for Lemma 9.2. Split the argument of `f` into more shares than it has bits. Then the value of `f` is a sum
with one term for each share, and that term does not depend on that share. -/
theorem exists_sharing (many : Fintype.card K < Fintype.card T) (f : (K → F2) → F2) :
    ∃ term : T → (T → K → F2) → F2, (∀ shares, ∑ t, term t shares = f fun k => ∑ t, shares t k) ∧
      ∀ t, DependsOn (term t) {t}ᶜ := by
  classical
  have misses (choice : K → T) : ∃ t, ∀ k, choice k ≠ t := by
    by_contra onto
    exact many.not_ge (Fintype.card_le_of_surjective choice (by simpa [Function.Surjective] using onto))
  choose missed spec using misses
  refine ⟨fun t shares => ∑ c, if missed c = t then part f c fun k => shares (c k) k else 0, fun shares => ?_,
    fun t shares shares' same => sum_congr rfl fun c _ => ?_⟩
  · rw [sum_comm, ← sum_part f fun k t => shares t k]
    simp
  · split_ifs with h
    · simp only [fun k => same (c k) (h ▸ spec c k)]
    · rfl

end RefutingSat
