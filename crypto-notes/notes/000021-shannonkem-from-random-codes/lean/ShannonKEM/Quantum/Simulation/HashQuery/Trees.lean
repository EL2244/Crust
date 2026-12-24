import ShannonKEM.Quantum.Simulation.LookUp
/-!
# Sums and comparisons by binary trees

These trees read their input in place, with one operation for each bit. The last gadget multiplies by a
fixed matrix with one operation for every four entries, by the method of the four Russians.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function
variable {W ι κ J : Type}

/-- A tree computes every function `total` that stays the same when pairs of bits are merged by `op`. -/
theorem writes_tree (op : Bit → Bit → Bit) (total : ∀ (ι : Type) [Fintype ι], Bits ι → Bit)
    (level : ∀ (ι : Type) [Fintype ι] (b r : ℕ) (e : (Fin b ⊕ Fin b) ⊕ Fin r ≃ ι) (x : Bits ι),
      total _ ((fun j => op (x (e (inl (inl j)))) (x (e (inl (inr j))))) ⧺ fun j => x (e (inr j))) =
        total ι x)
    (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2 ^ n →
    Writes (Fintype.card ι * 2 + 2) (2 * n + 2) fun _ (_ : Bits W) x (_ : Unit) => total ι x := by
  induction n with
  | zero =>
    intro ι _ few
    exact Gadget.congr (Gadget.gate (ι := ι) (by omega) (total ι)) (by simp) (by simp)
      (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  | succ n ih =>
    intro ι _ few
    obtain ⟨b, r, count, half⟩ : ∃ b r, Fintype.card ι = b + b + r ∧ b + r ≤ 2 ^ n :=
      ⟨Fintype.card ι / 2, Fintype.card ι % 2, by omega⟩
    obtain ⟨e⟩ : Nonempty ((Fin b ⊕ Fin b) ⊕ Fin r ≃ ι) := ⟨Fintype.equivOfCardEq (by simp [count])⟩
    have pairs := Gadget.within (Gadget.bitwise₂ (W := W) (ι := Fin b) op) (e ∘ inl)
      (e.injective.comp inl_injective) id
    have rest := Gadget.within (ih (Fin b ⊕ Fin r) (by simpa using half)) (ι' := ι ⊕ Fin b)
      (inr ⧺ fun j => inl (e (inr j))) (by rintro (_ | _) (_ | _) <;> simp) id
    refine (pairs.andThen rest).keep inr inr_injective ?_ (by push_cast; linarith)
      (fun _ _ x _ => Eq.trans (congrArg (total _) (funext ?_)) (level ι b r e x)) fun _ _ _ => rfl
    · simp only [count, Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    · rintro (_ | _) <;> rfl

theorem writes_sum [Fintype ι] (n : ℕ) (few : Fintype.card ι ≤ 2 ^ n) :
    Writes (Fintype.card ι * 2 + 2) (2 * n + 2)
      fun _ (_ : Bits W) (x : Bits ι) (_ : Unit) => ∑ i, x i :=
  writes_tree (· + ·) (fun _ _ x => ∑ i, x i) (fun _ _ _ _ e x => by
    refine Eq.trans ?_ (Fintype.sum_equiv e (fun j => x (e j)) x fun _ => rfl)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]) n ι few

/-- One tree checks the places where `v` has a zero, and another those where it has a one. -/
theorem writes_equals [Fintype ι] (n : ℕ) (few : Fintype.card ι ≤ 2 ^ n) (v : Bits ι) :
    Writes (Fintype.card ι * 2 + 6) (4 * n + 6)
      fun _ (_ : Bits W) (x : Bits ι) (_ : Unit) => truth (x = v) := by
  have signals (c : Bit) (p : Prop) : truth p + c + 1 = c ↔ p :=
    ((by decide : ∀ a c : Bit, a + c + 1 = c ↔ a = 1) _ c).trans truth_eq_one
  have count : Fintype.card {i // v i = 0} + Fintype.card {i // v i = 1} ≤ Fintype.card ι := by
    rw [← Fintype.card_sum]
    refine Fintype.card_le_of_injective (Subtype.val ⧺ Subtype.val) ?_
    rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) (rfl : i = j)
    exacts [rfl, absurd (hi.symm.trans hj) (by decide), absurd (hi.symm.trans hj) (by decide), rfl]
  have tree (c : Bit) (few) := Gadget.within (writes_tree (W := W)
    (fun a b => truth (a = c ∧ b = c) + c + 1) (fun _ _ x => truth (∀ i, x i = c) + c + 1)
    (fun _ _ _ _ e x => congrArg (· + c + 1) (truth_congr (by
      rw [e.surjective.forall]
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, signals, forall_and])))
    n {i // v i = c} few) Subtype.val Subtype.val_injective id
  refine (Gadget.into (Gadget.pair (tree 0 (by omega)) (tree 1 (by omega)))
    (Gadget.gate₂ (fun a b => truth (a = 0 ∧ b = 1)) (inl ()) (inr ()) inl_ne_inr)).congr ?_ (by linarith)
    (fun _ _ x _ => truth_congr ((and_congr (signals 0 _) (signals 1 _)).trans ?_)) fun _ _ _ => rfl
  · have := (Nat.cast_le (α := ℝ)).2 count
    push_cast at this
    linarith
  · refine ⟨fun h => funext fun i => ?_, fun h => ⟨fun i => h ▸ i.2, fun i => h ▸ i.2⟩⟩
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (v i) with hi | hi
    exacts [(h.1 ⟨i, hi⟩).trans hi.symm, (h.2 ⟨i, hi⟩).trans hi.symm]

/-- The product with a fixed matrix. Each output adds one subset sum from every group of four bits. -/
theorem writes_product [Fintype J] [Fintype κ] (n : ℕ) (few : Fintype.card J ≤ 2 ^ n)
    (M : κ → Bits (J × Fin 4)) :
    Writes (Fintype.card J * 32 + Fintype.card κ * (Fintype.card J * 2 + 2))
      (32 + Fintype.card κ * (2 * n + 2)) fun _ (_ : Bits W) x k => ∑ p, M k p * x p := by
  have pools : Writes (Fintype.card J * 32) 32
      fun _ (_ : Bits W) (x : Bits (J × Fin 4)) (p : J × Bits (Fin 4)) => ∑ i, p.2 i * x (p.1, i) :=
    (Gadget.parallel (Gadget.sums 4) Prod.mk (fun _ _ h => h) fun _ : J => id).congr
      (by norm_num) (by norm_num) (fun _ _ _ _ => Finset.sum_congr rfl fun _ _ => mul_comm ..)
      fun _ _ _ => Finset.sum_const_zero
  have rows := Gadget.inTurn fun k => Gadget.within (writes_sum (W := W) n few)
    (fun j => (j, fun i => M k (j, i))) (fun _ _ h => congrArg Prod.fst h) id
  exact (Gadget.into pools rows).keep (·, ()) (fun _ _ h => congrArg Prod.fst h) le_rfl le_rfl
    (fun _ _ x k => (Fintype.sum_prod_type fun p => M k p * x p).symm) fun _ _ _ => Finset.sum_const_zero

end ShannonKEM.KEM.Simulation.HashQuery
