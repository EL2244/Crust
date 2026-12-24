import KRW.Formulas.Cost

/-!
# Formulas that may have to be monotone

The two examples of Appendix B are built from the same ANDs and ORs. In one of them no variable may be negated.
-/

noncomputable section

namespace KRW.Elementary

open Complexity Finset

variable {ι κ : Type} {monotone : Bool} {d d' k : ℕ} {p p' : (ι → Bool) → Prop}

/-- A formula of depth at most `d` decides `p`. If the flag is set, the formula is monotone. -/
def HasFormula (monotone : Bool) (d : ℕ) (p : (ι → Bool) → Prop) : Prop :=
  ∃ F : DeMorganFormula ι, (monotone → F.IsMonotone) ∧ F.depth ≤ d ∧ ∀ x, F.eval x = true ↔ p x

namespace HasFormula

theorem mono (h : HasFormula monotone d p) (le : d ≤ d') : HasFormula monotone d' p :=
  Exists.imp (fun _ hF => ⟨hF.1, hF.2.1.trans le, hF.2.2⟩) h

theorem congr (h : HasFormula monotone d p) (e : ∀ x, p x ↔ p' x) : HasFormula monotone d p' :=
  (funext fun x => propext (e x)) ▸ h

theorem const (P : Prop) : HasFormula monotone 0 fun _ : ι → Bool => P := by
  classical
  exact ⟨.const P, fun _ => trivial, le_rfl, by simp [DeMorganFormula.eval]⟩

theorem var (i : ι) : HasFormula monotone 0 fun x => x i = true :=
  ⟨.lit i true, fun _ => rfl, le_rfl, by simp [DeMorganFormula.eval]⟩

theorem not (h : HasFormula false d p) : HasFormula false d fun x => ¬ p x := by
  obtain ⟨F, -, depth, hF⟩ := h
  exact ⟨F.negation, nofun, by simpa, by simp [← hF]⟩

theorem and (h : HasFormula monotone d p) (h' : HasFormula monotone d' p') :
    HasFormula monotone (max d d' + 1) fun x => p x ∧ p' x := by
  obtain ⟨F, mF, dF, hF⟩ := h
  obtain ⟨G, mG, dG, hG⟩ := h'
  exact ⟨F.and G, fun m => ⟨mF m, mG m⟩, Nat.succ_le_succ (max_le_max dF dG), by simp [DeMorganFormula.eval, hF, hG]⟩

theorem or (h : HasFormula monotone d p) (h' : HasFormula monotone d' p') :
    HasFormula monotone (max d d' + 1) fun x => p x ∨ p' x := by
  obtain ⟨F, mF, dF, hF⟩ := h
  obtain ⟨G, mG, dG, hG⟩ := h'
  exact ⟨F.or G, fun m => ⟨mF m, mG m⟩, Nat.succ_le_succ (max_le_max dF dG), by simp [DeMorganFormula.eval, hF, hG]⟩

/-- The AND and the OR of `2ᵏ` conditions are balanced trees. -/
theorem balanced {p : κ → (ι → Bool) → Prop} {s : Finset κ} (hs : #s ≤ 2 ^ k) (h : ∀ i, HasFormula monotone d (p i)) :
    (HasFormula monotone (d + k) fun x => ∀ i ∈ s, p i x) ∧ HasFormula monotone (d + k) fun x => ∃ i ∈ s, p i x := by
  classical
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨((const True).mono d.zero_le).congr (by simp), ((const False).mono d.zero_le).congr (by simp)⟩
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hs ne.card_pos)
      simpa using h i
  | succ k ih =>
    obtain ⟨t, sub, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    have left := ih (s := t) (by omega)
    have right := ih (s := s \ t) (by have := card_sdiff_add_card_eq_card sub; omega)
    rw [← union_sdiff_of_subset sub]
    exact ⟨((left.1.and right.1).mono (by omega)).congr fun x => forall_mem_union.symm,
      ((left.2.or right.2).mono (by omega)).congr fun x => by simp only [mem_union, or_and_right, exists_or]⟩

theorem all [Fintype κ] {p : κ → (ι → Bool) → Prop} (hκ : Fintype.card κ ≤ 2 ^ k) (h : ∀ i, HasFormula monotone d (p i)) :
    HasFormula monotone (d + k) fun x => ∀ i, p i x := (balanced (s := univ) hκ h).1.congr (by simp)

theorem any [Fintype κ] {p : κ → (ι → Bool) → Prop} (hκ : Fintype.card κ ≤ 2 ^ k) (h : ∀ i, HasFormula monotone d (p i)) :
    HasFormula monotone (d + k) fun x => ∃ i, p i x := (balanced (s := univ) hκ h).2.congr (by simp)

end HasFormula

end KRW.Elementary
