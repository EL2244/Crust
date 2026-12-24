import ShannonKEM.Quantum.Simulation.Schedules
/-!
# Comparing a register with stored strings

Gadgets that test whether some qubits hold a stored string, and that decode them into one indicator bit for
each value.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {W ι : Type} {p q : Prop}

/-- A proposition as a bit. -/
def truth (p : Prop) : Bit := if p then 1 else 0

theorem truth_pos (h : p) : truth p = 1 := ite_eq_left h
theorem truth_neg (h : ¬ p) : truth p = 0 := ite_eq_right h
theorem truth_congr (h : p ↔ q) : truth p = truth q := congrArg truth (propext h)

@[simp] theorem truth_eq_one : truth p = 1 ↔ p := by by_cases h : p <;> simp [truth, h]

theorem truth_and : truth (p ∧ q) = truth p * truth q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [truth, hp, hq]

namespace Gadget

theorem gate₂ (op : Bit → Bit → Bit) (a b : ι) (h : a ≠ b) :
    Writes 2 2 fun _ (_ : Bits W) (x : Bits ι) (_ : Unit) => op (x a) (x b) :=
  within (gate (W := W) (ι := Bool) (by simp) fun x => op (x true) (x false)) (cond · a b)
    (by rintro (_ | _) (_ | _) <;> simp [h, h.symm]) id

theorem bitwise₂ [Fintype ι] (op : Bit → Bit → Bit) : Writes (Fintype.card ι * 2) 2
    fun _ (_ : Bits W) (x : Bits (ι ⊕ ι)) i => op (x (inl i)) (x (inr i)) :=
  (parallel (gate₂ (W := W) op true false (by simp)) (fun (i : ι) b => cond b (inl i) (inr i))
    (by rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> simp) fun _ => id).keep (·, ())
    (fun _ _ h => congrArg Prod.fst h) le_rfl le_rfl (fun _ _ _ _ => rfl)
    fun _ _ _ => Finset.sum_const_zero

/-- The conjunction of many bits, by a binary tree. -/
theorem all (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2 ^ n →
    Writes (Fintype.card ι * 2 + 2 * n + 2) (4 * n + 2)
      fun _ (_ : Bits W) (x : Bits ι) (_ : Unit) => truth (∀ i, x i = 1) := by
  induction n with
  | zero =>
    intro ι _ few
    exact Gadget.congr (gate (ι := ι) (by omega) fun x => truth (∀ i, x i = 1))
      (by simp) (by simp) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  | succ n ih =>
    intro ι _ few
    obtain ⟨b, r, total, odd, half⟩ : ∃ b r, Fintype.card ι = b + b + r ∧ r ≤ 1 ∧ b + r ≤ 2 ^ n :=
      ⟨Fintype.card ι / 2, Fintype.card ι % 2, by omega⟩
    obtain ⟨e⟩ : Nonempty ((Fin b ⊕ Fin b) ⊕ Fin r ≃ ι) := ⟨Fintype.equivOfCardEq (by simp [total])⟩
    have level := pair (within (bitwise₂ (W := W) (ι := Fin b) fun x y => truth (x = 1 ∧ y = 1))
      (e ∘ inl) (e.injective.comp inl_injective) id) (copy (e ∘ inr) (e.injective.comp inr_injective))
    refine (into level (ih (Fin b ⊕ Fin r) (by simpa using half))).congr ?_
      (by push_cast; linarith) (fun _ _ x _ => truth_congr ⟨fun h i => ?_, ?_⟩) fun _ _ _ => rfl
    · have : (r : ℝ) ≤ 1 := by exact_mod_cast odd
      simp only [total, Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    · obtain ⟨(j | j) | j, rfl⟩ := e.surjective i
      exacts [(truth_eq_one.1 (h (inl j))).1, (truth_eq_one.1 (h (inl j))).2, h (inr j)]
    · rintro h (j | j)
      exacts [truth_pos ⟨h _, h _⟩, h _]

/-- Whether the qubits hold the same string as the wires. -/
theorem equalsKey [Fintype ι] (n : ℕ) (few : Fintype.card ι ≤ 2 ^ n) :
    Writes (Fintype.card ι * 6 + 2 * n + 2) (4 * n + 6)
      fun _ (c x : Bits ι) (_ : Unit) => truth (∀ i, x i = c i) := by
  have compare : Writes (Fintype.card ι * 4) 4 fun _ (c x : Bits ι) i => truth (x i = c i) :=
    (andThen (load (ι := ι) (id : ι → ι)) (bitwise₂ fun a b => truth (a = b))).keep inr inr_injective
      (by linarith) (by norm_num) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  exact (into compare (all n ι few)).congr (by linarith) (by linarith)
    (fun _ _ _ _ => truth_congr (by simp)) fun _ _ _ => rfl

/-- One indicator bit for each string of length `s`. -/
theorem decoder (s : ℕ) : Writes (2 ^ s * 4) (2 ^ s * 4)
    fun _ (_ : Bits W) (x u : Bits (Fin s)) => truth (∀ j, x j = u j) := by
  induction s with
  | zero =>
    exact keep (gate (ι := Fin 0) (by simp) fun _ => 1) (fun _ => ())
      (fun _ _ _ => Subsingleton.elim _ _) (by norm_num) (by norm_num)
      (fun _ _ _ _ => (truth_pos fun j => j.elim0).symm) fun _ _ _ => rfl
  | succ s ih =>
    have last := inTurn fun u : Bits (Fin (s + 1)) =>
      gate₂ (W := W) (ι := Fin (s + 1) ⊕ Bits (Fin s)) (fun a b => truth (a = u 0 ∧ b = 1))
        (inl 0) (inr fun j => u j.succ) inl_ne_inr
    have count : (Fintype.card (Bits (Fin (s + 1))) : ℝ) = 2 ^ (s + 1) := by
      rw [Fintype.card_pi_const, ZMod.card]; push_cast; rfl
    have cost : (2 : ℝ) ^ s * 4 + 2 ^ (s + 1) * 2 ≤ 2 ^ (s + 1) * 4 := by rw [pow_succ]; linarith
    rw [count] at last
    exact ((within ih Fin.succ (fun _ _ => Fin.succ_inj.1) id).andThen last).keep (fun u => inr (u, ()))
      (fun _ _ h => by simpa using h) cost cost
      (fun _ _ _ _ => truth_congr (by simp [Fin.forall_fin_succ])) (by simp)

end Gadget
end ShannonKEM.KEM.Simulation
