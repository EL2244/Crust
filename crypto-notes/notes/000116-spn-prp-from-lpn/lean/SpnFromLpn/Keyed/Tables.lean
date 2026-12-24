import SpnFromLpn.Keyed.Wires
import Shared.Cryptography.Indist

/-!
# Permutations that look alike when shown in full

The tree that we choose for an attacker has so few wires that the reduction can afford to read its whole table. So a
distinguisher is shown the permutation matrix, where the paper gives it an oracle. Multiplying by a fixed permutation only
rearranges the matrix, so one factor of a product can be replaced without simulating the others (compare Lemma 8.4).
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv

variable {V W A : Type} [Finite V] [Finite W] {S : ℕ} {ε δ : ℝ}

open Classical in
/-- A permutation of the values of some wires is written as its permutation matrix. -/
scoped instance : Bits (Perm (W → F2)) := ⟨(W → F2) × (W → F2), fun p π => if π p.1 = p.2 then 1 else 0⟩

theorem bit_perm (x y : W → F2) (π : Perm (W → F2)) [Decidable (π x = y)] :
    bit (α := Perm (W → F2)) (x, y) π = if π x = y then 1 else 0 := by
  change @ite _ _ (_) _ _ = _
  congr

/-- A map needs no gates if each entry of its value is a constant or an entry of its argument. -/
theorem isProj_of_entries {f : Perm (V → F2) → Perm (W → F2)}
    (h : ∀ x y, (∀ π, f π x ≠ y) ∨ ∃ x' y', ∀ π, f π x = y ↔ π x' = y') : IsProj f := by
  classical
  rintro ⟨x, y⟩
  obtain h | ⟨x', y', h⟩ := h x y
  · exact .inr ⟨0, funext fun π => ((bit_perm x y _).trans (ite_eq_right (h π))).symm⟩
  · exact .inl ⟨(x', y'), funext fun π =>
      (bit_perm x' y' π).trans <| (if_congr (h π).symm rfl rfl).trans (bit_perm x y _).symm⟩

variable {μ μ' ν ν' : Law (Perm (V → F2))}

/-- Independent factors can be replaced, at no cost in size. -/
theorem indist_mul (h : μ ≈[S, ε] μ') (h' : ν ≈[S, δ] ν') : μ * ν ≈[S, ε + δ] μ' * ν' := by
  refine Indist.trans (ν := μ' * ν) ?_ ?_
  · rw [mul_eq_bind', mul_eq_bind']
    exact .bind _ fun b => h.map_proj (isProj_of_entries fun x y => .inr ⟨b x, y, fun _ => .rfl⟩)
  · exact .bind _ fun a => h'.map_proj (isProj_of_entries fun x y => .inr ⟨x, a.symm y, fun _ => a.eq_symm_apply.symm⟩)

theorem indist_pow (h : μ ≈[S, ε] ν) (n : ℕ) : μ ^ n ≈[S, n * ε] ν ^ n := by
  induction n with
  | zero => simpa using Indist.refl _
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using indist_mul ih h

theorem indist_onWires (h : μ ≈[S, ε] ν) (e : V ↪ W) : μ.map (onWires e) ≈[S, ε] ν.map (onWires e) := by
  refine h.map_proj (isProj_of_entries fun x y => ?_)
  by_cases outside : ∀ w, (∀ v, e v ≠ w) → x w = y w
  · refine .inr ⟨fun v => x (e v), fun v => y (e v), fun π => ⟨fun h => by simp [← h], fun h => ?_⟩⟩
    exact funext_inside_outside e (by simp [h]) fun w hw => by rw [onWires_of_ne hw, outside w hw]
  · exact .inl fun π h => outside fun w hw => by rw [← h, onWires_of_ne hw]

/-! ## Shuffling a deck by a function of the address -/

/-- Shuffle the deck by `γ a`, where `a` is the value of the address. -/
def controlled : ((A → F2) → Shuffle) →* Perm (A ⊕ Fin 4 → F2) where
  toFun γ :=
    { toFun x := Sum.elim (fun a => x (.inl a)) ((γ fun a => x (.inl a)).val fun j => x (.inr j))
      invFun x := Sum.elim (fun a => x (.inl a)) ((γ fun a => x (.inl a)).val.symm fun j => x (.inr j))
      left_inv x := by funext w; cases w <;> simp
      right_inv x := by funext w; cases w <;> simp }
  map_one' := Equiv.ext fun x => by funext w; cases w <;> rfl
  map_mul' _ _ := Equiv.ext fun x => by funext w; cases w <;> rfl

@[simp] theorem controlled_inl (γ : (A → F2) → Shuffle) (x : A ⊕ Fin 4 → F2) (a : A) :
    controlled γ x (.inl a) = x (.inl a) := rfl

@[simp] theorem controlled_inr (γ : (A → F2) → Shuffle) (x : A ⊕ Fin 4 → F2) (j : Fin 4) :
    controlled γ x (.inr j) = (γ fun a => x (.inl a)).val (fun j => x (.inr j)) j := rfl

/-- Shuffle the deck by a truly random function of the address. -/
def randomShuffle (A : Type) [Finite A] : Law (Perm (A ⊕ Fin 4 → F2)) := law (controlled (A := A))

/-- The circuit shuffles its deck by a pseudorandom function of the address: if a truly random shuffle were made first,
an attacker who sees the whole table would not notice. -/
def ShufflesDeck [Finite A] (c : KeyedCircuit (A ⊕ Fin 4)) (S : ℕ) (ε : ℝ) : Prop :=
  run c ≈[S, ε] run c * randomShuffle A

end SpnFromLpn
