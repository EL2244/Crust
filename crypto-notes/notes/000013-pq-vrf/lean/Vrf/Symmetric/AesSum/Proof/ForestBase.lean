import Vrf.Symmetric.AesSum.Proof.Graph
/-! # Components: how a new edge merges them, and two sums over a forest -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Finset
variable {X : Type} {L : List (X × X)} {e : X × X} {u w x : X}

theorem Joined.refl (L : List (X × X)) (u : X) : Joined L u u := fun _ _ => Iff.rfl
theorem Joined.symm (h : Joined L u w) : Joined L w u := fun s hs => (h s hs).symm
theorem Joined.trans (h : Joined L u w) (h' : Joined L w x) : Joined L u x := fun s hs => (h s hs).trans (h' s hs)
theorem Joined.edge (h : e ∈ L) : Joined L e.1 e.2 := fun _ hs => hs e h
theorem Joined.cut (u : X) : ∀ e ∈ L, Joined L u e.1 ↔ Joined L u e.2 :=
  fun _ he => ⟨fun h => h.trans (.edge he), fun h => h.trans (Joined.edge he).symm⟩
theorem Joined.cons (h : Joined L u w) : Joined (e :: L) u w := fun s hs => h s fun a ha => hs a (.tail _ ha)

theorem joined_cons : Joined (e :: L) u w ↔
    Joined L u w ∨ (Joined L e.1 u ∧ Joined L e.2 w) ∨ (Joined L e.2 u ∧ Joined L e.1 w) := by
  have he : Joined (e :: L) e.1 e.2 := .edge (.head _)
  constructor
  · intro h
    refine (h (fun w => Joined L u w ∨ (Joined L e.1 u ∧ Joined L e.2 w) ∨ (Joined L e.2 u ∧ Joined L e.1 w)) ?_).1
      (.inl (.refl _ _))
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · constructor
      · rintro (h | ⟨h, h'⟩ | ⟨h, -⟩)
        · exact .inr (.inl ⟨h.symm, .refl _ _⟩)
        · exact .inr (.inl ⟨h, .refl _ _⟩)
        · exact .inl h.symm
      · rintro (h | ⟨h, -⟩ | ⟨h, h'⟩)
        · exact .inr (.inr ⟨h.symm, .refl _ _⟩)
        · exact .inl h.symm
        · exact .inr (.inr ⟨h, .refl _ _⟩)
    · simp only [Joined.cut _ a ha]
  · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact h.cons
    · exact h.cons.symm.trans (he.trans h'.cons)
    · exact h.cons.symm.trans (he.symm.trans h'.cons)

variable [Fintype X]
/-- The component of a block. -/
def comp (L : List (X × X)) (u : X) : Finset X := univ.filter (Joined L u)
@[simp] theorem mem_comp : w ∈ comp L u ↔ Joined L u w := by simp [comp]
theorem card_comp : (comp L u).card = size L u := rfl
theorem Joined.comp_eq (h : Joined L u w) : comp L u = comp L w := by
  ext x; simp only [mem_comp]; exact ⟨h.symm.trans, h.trans⟩
theorem Joined.size_eq (h : Joined L u w) : size L u = size L w := congrArg card h.comp_eq
theorem size_pos (L : List (X × X)) (u : X) : 0 < size L u := card_pos.2 ⟨u, mem_comp.2 (.refl _ _)⟩
theorem size_nil (u : X) : size [] u = 1 := by
  refine card_eq_one.2 ⟨u, ?_⟩
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => ((h (u = ·) (by simp)).1 rfl).symm, fun h => h ▸ .refl _ _⟩

theorem comp_cons_in (h : Joined L e.1 u ∨ Joined L e.2 u) : comp (e :: L) u = comp L e.1 ∪ comp L e.2 := by
  ext w
  simp only [mem_comp, mem_union, joined_cons]
  constructor
  · rintro (h' | ⟨-, h'⟩ | ⟨-, h'⟩)
    · exact h.imp (·.trans h') (·.trans h')
    · exact .inr h'
    · exact .inl h'
  · rcases h with h | h <;> rintro (h' | h')
    · exact .inl (h.symm.trans h')
    · exact .inr (.inl ⟨h, h'⟩)
    · exact .inr (.inr ⟨h, h'⟩)
    · exact .inl (h.symm.trans h')
theorem comp_cons_out (h : ¬ (Joined L e.1 u ∨ Joined L e.2 u)) : comp (e :: L) u = comp L u := by
  ext w
  simp only [mem_comp, joined_cons]
  exact ⟨fun h' => h'.elim id fun h' => (h (h'.imp (·.1) (·.1))).elim, .inl⟩

/-- How a sum of a function of the sizes changes when an edge merges two components. -/
theorem sum_size_cons (h : ¬ Joined L e.1 e.2) (F : ℕ → ℝ) : ∑ u, F (size (e :: L) u) =
    ∑ u, F (size L u) + size L e.1 * (F (size L e.1 + size L e.2) - F (size L e.1))
      + size L e.2 * (F (size L e.1 + size L e.2) - F (size L e.2)) := by
  have hd : Disjoint (comp L e.1) (comp L e.2) :=
    disjoint_left.2 fun a h1 h2 => h ((mem_comp.1 h1).trans (mem_comp.1 h2).symm)
  have key : ∀ u, F (size (e :: L) u) = F (size L u)
      + (if u ∈ comp L e.1 then F (size L e.1 + size L e.2) - F (size L e.1) else 0)
      + (if u ∈ comp L e.2 then F (size L e.1 + size L e.2) - F (size L e.2) else 0) := by
    intro u
    simp only [mem_comp]
    by_cases h1 : Joined L e.1 u
    · have h2 : ¬ Joined L e.2 u := fun h2 => h (h1.trans h2.symm)
      rw [← card_comp, comp_cons_in (.inl h1), card_union_of_disjoint hd, if_pos h1, if_neg h2, ← h1.size_eq]
      simp [card_comp]
    · by_cases h2 : Joined L e.2 u
      · rw [← card_comp, comp_cons_in (.inr h2), card_union_of_disjoint hd, if_neg h1, if_pos h2, ← h2.size_eq]
        simp [card_comp]
      · rw [← card_comp, comp_cons_out (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2]
        simp [card_comp]
  simp only [key, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_comp]

theorem sum_size (hF : Forest L) : ∑ u, ((size L u : ℝ) - 1) = 2 * pairs L := by
  induction L with
  | nil => simp [size_nil, pairs]
  | cons e L ih =>
    rw [sum_size_cons hF.1 fun n => (n : ℝ) - 1, ih hF.2, pairs]
    push_cast; ring
theorem sum_inv_size (hF : Forest L) : ∑ u, (1 - (size L u : ℝ)⁻¹) = L.length := by
  induction L with
  | nil => simp [size_nil]
  | cons e L ih =>
    have h1 : (0 : ℝ) < size L e.1 := Nat.cast_pos.2 (size_pos _ _)
    have h2 : (0 : ℝ) < size L e.2 := Nat.cast_pos.2 (size_pos _ _)
    rw [sum_size_cons hF.1 fun n => 1 - (n : ℝ)⁻¹, ih hF.2, List.length_cons]
    push_cast; field_simp; ring

/-! Solutions of the sums. -/
variable [AddCommGroup X] {M : List ((X × X) × X)} {f g : X → X}
omit [Fintype X]
theorem Solves.shift (xor : ∀ x : X, x + x = 0) (h : Solves M f) (u d : X) :
    Solves M fun x => f x + if Joined (M.map (·.1)) u x then d else 0 := by
  intro r hr
  have := Joined.cut u _ (List.mem_map_of_mem (f := (·.1)) hr)
  simp only [this]
  rw [← h r hr, add_add_add_comm, xor, add_zero]
theorem Solves.cons (xor : ∀ x : X, x + x = 0) (h : Solves M f) (he : ¬ Joined (M.map (·.1)) e.1 e.2) (v : X) :
    Solves ((e, v) :: M) fun x => f x + if Joined (M.map (·.1)) e.1 x then v - f e.1 - f e.2 else 0 := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · simp only [if_pos (Joined.refl _ _), if_neg he]; abel
  · exact h.shift xor _ _ r hr
theorem exists_solves (xor : ∀ x : X, x + x = 0) (hF : Forest (M.map (·.1))) : ∃ f, Solves M f := by
  induction M with
  | nil => exact ⟨id, fun _ h => nomatch h⟩
  | cons r M ih => obtain ⟨f, hf⟩ := ih hF.2; exact ⟨_, hf.cons xor hF.1 r.2⟩
theorem Solves.sub_eq (xor : ∀ x : X, x + x = 0) (hf : Solves M f) (hg : Solves M g)
    (h : Joined (M.map (·.1)) u w) : g u - f u = g w - f w := by
  refine (h (fun x => g u - f u = g x - f x) ?_).1 rfl
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  have : g r.1.1 - f r.1.1 = g r.1.2 - f r.1.2 := by
    rw [← neg_eq_of_add_eq_zero_right (xor (g r.1.2 - f r.1.2)), eq_neg_iff_add_eq_zero, ← add_sub_add_comm,
      hg r hr, hf r hr, sub_self]
  rw [this]
theorem Solves.inj (xor : ∀ x : X, x + x = 0) (hf : Solves M f) (hc : ¬ Clash M)
    (h : Joined (M.map (·.1)) u w) (hw : f u = f w) : u = w := by
  by_contra hne
  refine hc ⟨u, w, hne, fun g hg => ?_⟩
  have := hf.sub_eq xor hg h
  rwa [hw, sub_left_inj] at this
theorem Clash.joined (xor : ∀ x : X, x + x = 0) (hf : Solves M f) (hc : Clash M) :
    ∃ u w, u ≠ w ∧ Joined (M.map (·.1)) u w ∧ f u = f w := by
  obtain ⟨u, w, hne, h⟩ := hc
  refine ⟨u, w, hne, ?_, h f hf⟩
  by_contra hj
  have := h _ (hf.shift xor u (u - w))
  simp only [if_pos (Joined.refl _ _), if_neg hj, h f hf, add_right_inj, sub_eq_zero] at this
  exact hne this
end Vrf.Symmetric.AesSum
