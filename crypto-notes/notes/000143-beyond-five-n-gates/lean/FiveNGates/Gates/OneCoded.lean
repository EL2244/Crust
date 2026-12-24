import FiveNGates.Gates.Saving

/-!
# Little of the saving is lost in the contraction (Lemma 9.3)

Contracted wires are not edges of the kernel, so the count can save nothing on them. Fortunately they are rarely coded:
the first wire to leave an inner vertex carries a snipped input that no AND gate has seen yet, so it is fresh.
-/

namespace FiveNGates

open Finset Classical

variable {n : ℕ} {D : Drawing n} {K : Snipping D} {C : Circuit D} {x : Fin n} {w : D.Wire} {code : Code C}

/-- An input affects nothing before the vertex that it hangs from. -/
theorem Circuit.val_eq_before_input (C : Circuit D) {t t' : BitString n} (same : ∀ y, y ≠ x → t' y = t y)
    (ne : w ≠ .input x) (before : D.place (D.head w) ≤ D.place (D.head (.input x))) : C.val t' w = C.val t w := by
  have earlier {w w' : D.Wire} (h : D.head w' = D.tail w) (before : D.place (D.head w) ≤ D.place (D.head (.input x))) :
      D.place (D.head w') < D.place (D.head (.input x)) := h ▸ (D.place_lt w).trans_le before
  induction w using D.induction with
  | input y => simpa using same y (by simpa using ne)
  | gate g ih =>
    have lt (i) := earlier (D.head_arg g i) before
    simp only [val_gate, fun i => ih i (fun eq => (lt i).ne (by rw [eq])) (lt i).le]
  | branch k b ih =>
    have lt := earlier (D.head_stem k) before
    simp only [val_branch, ih (fun eq => lt.ne (by rw [eq])) lt.le]

namespace Snipping

/-- An argument of an AND gate cannot feel a snipped input before a wire has left its inner vertex. -/
theorem IsModified.agreeBefore (modified : K.IsModified C) (hx : x ∈ K.inputs) {m : ℕ}
    (first : ∀ w, D.tail w = D.head (.input x) → m ≤ D.time w) {t t' : BitString n} (same : ∀ y, y ≠ x → t' y = t y) :
    C.AgreeBefore m t t' := fun w and lt => by
  refine C.val_eq_outside (R := {v | v = .input x ∨ v = D.head (.input x)})
    (fun y h => same y fun eq => h (.inl (eq ▸ rfl)))
    (fun h => h.elim (by rwa [·] at and) fun eq => modified.not_isAnd (K.isInner_head hx) (eq ▸ and)) ?_
  rintro e ⟨inside | inside, outside⟩ le
  · exact (outside (.inr (by rw [Drawing.tail_eq_input.1 inside]))).elim
  · exact absurd (first e inside) (by omega)

/-- The first wire out of an inner vertex is fresh, if it enters an AND gate. -/
theorem IsModified.isFresh (modified : K.IsModified C) (hx : x ∈ K.inputs) (tail : D.tail w = D.head (.input x))
    (first : ∀ w', D.tail w' = D.head (.input x) → D.time w ≤ D.time w') (and : C.IsAnd (D.head w)) : C.IsFresh w := by
  have same (y) (ne : y ≠ x) : (Pi.single x 1 : BitString n) y = (0 : BitString n) y := by simp [ne]
  refine ⟨and, 0, Pi.single x 1, modified.agreeBefore hx first same, ?_⟩
  -- Flipping the input flips the wire, since an inner fork copies it and an inner gate adds it.
  cases w with
  | input y => exact (D.head_ne_input _ y tail.symm).elim
  | branch k b => simp [C.val_branch, ← Drawing.head_eq_fork.1 tail.symm]
  | gate g =>
    obtain ⟨i, eq⟩ := Drawing.head_eq_gate.1 tail.symm
    rw [C.val_gate_at _ g i, C.val_gate_at _ g i, ← eq, modified g i (readOnce_arg.2 ⟨x, hx, eq.symm⟩),
      C.val_eq_before_input (w := D.arg g (!i)) same (by simp [eq]) (by simp [eq])]
    simp

/-- An exit is coded only if another wire from the same fork enters an inner gate. Then it saves at most half a bit. -/
theorem IsModified.saving_exit_le (modified : K.IsModified C) (modest : code.IsModest) (t : BitString n)
    (hx : x ∈ K.inputs) :
    1 - code.bits t (K.exit x) ≤ ind (∃ e : K.Edge, D.head (.input x) = D.tail e ∧ K.IsInner (D.head e)) / 2 := by
  have affine : ¬C.IsAnd (D.tail (K.exit x)) := K.tail_exit hx ▸ modified.not_isAnd (K.isInner_head hx)
  by_cases h : ∃ e : K.Edge, D.head (.input x) = D.tail e ∧ K.IsInner (D.head e)
  · rw [ind_of h]
    linarith [modest.half t (K.exit x) fun both => affine both.2]
  -- Otherwise the exit is the first wire out of its inner vertex.
  have first (w) (tail : D.tail w = D.head (.input x)) : D.time (K.exit x) ≤ D.time w := by
    refine K.time_exit_le hx tail fun inner => h ⟨⟨w, fun y hy => ⟨?_, ?_⟩⟩, tail.symm, inner⟩ <;> rintro rfl
    exacts [D.head_ne_input _ y tail.symm, K.not_isInner_head_exit hy inner]
  have plain : code.bits t (K.exit x) = 1 := by
    by_cases and : C.IsAnd (D.head (K.exit x))
    exacts [modest.fresh t _ (modified.isFresh hx (K.tail_exit hx) first and), modest.away t _ and affine]
  rw [plain, ind_of_not h, sub_self, zero_div]

variable (K) in
/-- Exactly one snipped input hangs from each inner vertex. -/
theorem sum_ind_hangs (v : D.Vertex) : ∑ x ∈ K.inputs, ind (D.head (.input x) = v) = ind (K.IsInner v) := by
  by_cases inner : K.IsInner v
  · rw [ind_of inner]
    obtain ⟨x, hx, rfl⟩ := inner
    rw [sum_eq_single_of_mem x hx fun y hy ne => ind_of_not fun eq => ne (K.injective y hy x hx eq), ind_of rfl]
  · rw [ind_of_not inner, sum_eq_zero fun x hx => ind_of_not fun eq => inner ⟨x, hx, eq⟩]

/-- The contracted wires save at most half a bit for each edge between two inner vertices. -/
theorem IsModified.saving_contracted_le (modified : K.IsModified C) (modest : code.IsModest) (t : BitString n) :
    ∑ x ∈ K.inputs, (1 - code.bits t (.input x) + (1 - code.bits t (K.exit x))) ≤
      ∑ e : K.Edge, ind (K.IsInner (D.tail e)) * ind (K.IsInner (D.head e)) / 2 := by
  simp only [← K.sum_ind_hangs (D.tail _), sum_mul, sum_div]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  rw [modest.away t (.input x) (modified.not_isAnd (K.isInner_head hx)) id, sub_self, zero_add, ← sum_div]
  simp only [← ind_and]
  exact (modified.saving_exit_le modest t hx).trans (div_le_div_of_nonneg_right (ind_exists_le _) zero_le_two)

/-- **Lemma 9.3.** A piece without an inner gate saves only on its edge, and a piece with one saves at most half a
bit. -/
theorem IsModified.saving_le (modified : K.IsModified C) (modest : code.IsModest) (t : BitString n) :
    ∑ w, (1 - code.bits t w) ≤ ∑ e : K.Edge, if K.IsInner (D.head e) then 1 / 2 else 1 - code.bits t e := by
  rw [K.sum_wire]
  refine (add_le_add le_rfl (modified.saving_contracted_le modest t)).trans
    (sum_add_distrib.symm.trans_le (sum_le_sum fun e _ => ?_))
  split_ifs with head
  · by_cases tail : K.IsInner (D.tail e)
    · simp [head, tail, modest.away t e (modified.not_isAnd head) (modified.not_isAnd tail)]
    · rw [ind_of_not tail]
      linarith [modest.half t e fun both => modified.not_isAnd head both.1]
  · simp [head]

end Snipping

end FiveNGates
