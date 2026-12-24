import MinRankToLPN.Garbling.Parts

/-!
# Products of literals

The pads of the inputs are placed along products of `g + 1` literals. Those whose literals are *all* false at the secret input stay
hidden. There are enough of these, because they span the polynomials of degree `g + 1` that vanish at that input. (A literal may be
repeated, and equals its own square.)
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity Cryptography

variable {g M : ℕ}

/-- The value of a literal: 1 if it is active, and 0 if not. -/
def literal (ℓ : Literal M) (x : Str M) : F2 := x ℓ.1 + ℓ.2 + 1

theorem literal_eq_zero {ℓ : Literal M} {x : Str M} (h : x ℓ.1 ≠ ℓ.2) : literal ℓ x = 0 := (F2.ite_eq _ _).symm.trans (ite_eq_right h)

theorem degLE_literal (ℓ : Literal M) : DegLE (literal ℓ) 1 := ((DegLE.apply ℓ.1).add (DegLE.const ℓ.2)).add (DegLE.const 1)

/-- A conjunction of `g + 1` literals. -/
abbrev Term (g M : ℕ) : Type := Fin (g + 1) → Literal M

/-- The value of a conjunction. -/
def value (t : Term g M) (x : Str M) : F2 := ∏ u, literal (t u) x

theorem value_eq_zero {t : Term g M} {x : Str M} (u) (h : x (t u).1 ≠ (t u).2) : value t x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ u) (literal_eq_zero h)

theorem degLE_value_smul {V : Type} [AddCommGroup V] [Module F2 V] (t : Term g M) (v : V) : DegLE (fun x => value t x • v) (g + 1) :=
  ((DegLE.prod Finset.univ fun u _ => degLE_literal (t u)).smul (DegLE.const (d := 0) v)).mono (by simp)

/-- All the literals are false at `x`. -/
def Inactive (x : Str M) (t : Term g M) : Prop := ∀ u, x (t u).1 ≠ (t u).2

instance (x : Str M) : DecidablePred (Inactive (g := g) x) := fun _ => Classical.dec _

/-- A nonempty product of at most `n` bits is a product of exactly `n`, with repetitions. -/
theorem exists_prod_eq {ι : Type} {T : Finset ι} {n : ℕ} (nonempty : T.Nonempty) (card : T.card ≤ n) :
    ∃ f : Fin n → ι, ∀ y : ι → F2, ∏ i ∈ T, y i = ∏ u, y (f u) := by
  classical
  obtain ⟨e⟩ : Nonempty (T ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using card)
  have : Nonempty T := nonempty.elim fun i h => ⟨⟨i, h⟩⟩
  refine ⟨fun u => (Function.invFun e u : T), fun y => (F2.prod_eq_ite T y Iff.rfl).symm.trans
    (F2.prod_eq_ite _ _ ⟨fun h u _ => h _ (Function.invFun e u).2, fun h i mem => ?_⟩)⟩
  simpa only [Function.leftInverse_invFun e.injective ⟨i, mem⟩] using h (e ⟨i, mem⟩) (Finset.mem_univ _)

/-- A polynomial is its value at `x` plus a combination of the conjunctions that are inactive at `x`. -/
theorem exists_expansion {V : Type} [AddCommGroup V] [Module F2 V] (x : Str M) (p : Str M → V) (degree : DegLE p (g + 1)) :
    ∃ c : Term g M → V, ∀ z, p z = p x + ∑ t, value t z • if Inactive x t then c t else 0 := by
  classical
  suffices key : ∀ f : Str M → V, DegLE f (g + 1) →
      ∃ c : Term g M → V, ∀ z, f (z + x) = f 0 + ∑ t, value t z • if Inactive x t then c t else 0 by
    simpa only [add_add_cancel_right, zero_add] using key _ (degree.comp_affine (IsAffine.id.add (IsAffine.const x)))
  intro f degree
  induction degree using DegLE.induction with
  | zero => exact ⟨0, by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨c, h⟩ := h
    obtain ⟨c', h'⟩ := h'
    refine ⟨c + c', fun z => ?_⟩
    rw [Pi.add_apply, h, h', add_add_add_comm, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun t _ => by split_ifs <;> simp)
  | monomial T v card =>
    rcases T.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨0, by simp [monom]⟩
    obtain ⟨i, same⟩ : ∃ i : Fin (g + 1) → Fin M, ∀ y : Str M, monom T (bits y) = ∏ u, y (i u) :=
      (exists_prod_eq nonempty card).elim fun f h => ⟨fun u => Sigma.fst (f u), fun y => h (bits y)⟩
    let t : Term g M := fun u => (i u, x (i u) + 1)
    have inactive : Inactive x t := fun u => (by decide : ∀ b : F2, b ≠ b + 1) _
    refine ⟨fun t' => if t' = t then v else 0, fun z => ?_⟩
    have shifted : ∏ u, (z + x) (i u) = value t z :=
      Finset.prod_congr rfl fun u _ => (by decide : ∀ a b : F2, a + b = a + (b + 1) + 1) _ _
    rw [Finset.sum_eq_single t (fun t' _ ne => by simp [ne]) (by simp)]
    simp only [same, shifted]
    simp [inactive]

end MinRankToLPN.Pads
