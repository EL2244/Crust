import MappingClasses.Cover.Modular

/-!
# The covering map and its deck transformations

The tessellation is connected and simply connected, so each of its edges lies over exactly one edge of the surface. The
deck group is a subgroup of finite index in the modular group, and acts simply transitively on the lifts of each edge.
It has no torsion.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A sequence with `m` possible values repeats one of them within `m` steps. -/
theorem exists_repetition {m : ℕ} (f : ℕ → Fin m) : ∃ i n, 0 < n ∧ n ≤ m ∧ f (n + i) = f i := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (m + 1) => f i) (by simp)
  obtain lt | lt := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ne)
  · exact ⟨i, j - i, by omega, by omega, by rw [Nat.sub_add_cancel lt.le, eq]⟩
  · exact ⟨j, i - j, by omega, by omega, by rw [Nat.sub_add_cancel (le_of_lt lt), eq]⟩

namespace Triangulation

variable {T : Triangulation} {γ δ : Perm Cusp} {u v x y z : Cusp} {e e' : Fin T.size}

/-! ## The covering map -/

variable (T) in
open Classical in
/-- The oriented edge of the surface that lies under the edge `x → y`. -/
def under (x y : Cusp) : Fin T.size := if h : ∃ e, T.Over x y e then h.choose else ⟨0, T.size_pos⟩

theorem Over.farey (h : T.Over x y e) : Farey x y := by
  induction h with
  | base => exact farey_base
  | rev _ ih => exact ih.symm
  | next _ t => exact t.2.1

theorem under_of_not_farey (h : ¬ Farey x y) : T.under x y = ⟨0, T.size_pos⟩ := dite_eq_right fun ⟨_, k⟩ => h k.farey

/-- An edge lies over at most one edge of the surface. -/
theorem Over.unique (h : T.Over x y e) (h' : T.Over x y e') : e = e' := by
  obtain ⟨f, base, rev, next⟩ := farey_base.exists_rec ⟨0, T.size_pos⟩ (fun _ _ => T.rev) (fun _ _ => T.next)
    (fun _ _ e _ => T.rev_rev e) fun _ _ _ e _ => T.next_next_next e
  have key {x y : Cusp} {e : Fin T.size} (h : T.Over x y e) : f x y = e := by
    induction h with
    | base => exact base
    | rev h ih => rw [rev _ _ h.farey, ih]
    | next _ t ih => rw [next _ _ _ t, ih]
  rw [← key h, key h']

theorem Over.under_eq (h : T.Over x y e) : T.under x y = e :=
  have k : ∃ e, T.Over x y e := ⟨e, h⟩
  (dite_eq_left k).trans (k.choose_spec.unique h)

variable (T) in
/-- Every edge lies over an edge of the surface. -/
theorem over_under (h : Farey x y) : T.Over x y (T.under x y) := by
  obtain ⟨e, k⟩ := farey_base.induction (P := fun x y => ∃ e, T.Over x y e) ⟨_, .base⟩ (fun _ _ _ ⟨_, k⟩ => ⟨_, k.rev⟩)
    (fun _ _ _ t ⟨_, k⟩ => ⟨_, k.next t⟩) h
  rwa [k.under_eq]

theorem over_iff : T.Over x y e ↔ Farey x y ∧ T.under x y = e :=
  ⟨fun h => ⟨h.farey, h.under_eq⟩, fun h => h.2 ▸ T.over_under h.1⟩

theorem under_base : T.under ⊤ 0 = ⟨0, T.size_pos⟩ := Over.base.under_eq
theorem under_rev (h : Farey x y) : T.under y x = T.rev (T.under x y) := (T.over_under h).rev.under_eq
theorem under_next (h : FareyTriangle x y z) : T.under y z = T.next (T.under x y) :=
  ((T.over_under h.1).next h).under_eq

variable (T) in
/-- Every edge of the surface has a lift, because the surface is connected. -/
theorem exists_over (e : Fin T.size) : ∃ x y, T.Over x y e := by
  induction T.connected ⟨0, T.size_pos⟩ e with
  | refl => exact ⟨_, _, .base⟩
  | tail _ step ih =>
    obtain ⟨x, y, h⟩ := ih
    obtain rfl | rfl := step
    exacts [⟨_, _, h.rev⟩, ⟨_, _, h.next h.farey.triangle⟩]

variable (T) in
theorem over_liftEdge (e : Fin T.size) : T.Over (T.liftEdge e).1 (T.liftEdge e).2 e :=
  let ⟨x, y, h⟩ := T.exists_over e
  Classical.epsilon_spec (p := fun p : Cusp × Cusp => T.Over p.1 p.2 e) ⟨(x, y), h⟩

/-! ## The deck group -/

theorem Over.map (h : T.Over x y e) (hγ : γ ∈ T.deck) : T.Over (γ x) (γ y) e := (hγ.2 ..).2 h
theorem ccw_apply_iff (hγ : γ ∈ T.deck) : Ccw (γ x) (γ y) (γ z) ↔ Ccw x y z := hγ.1 ..
theorem preservesOrder_of_mem (h : γ ∈ T.deck) : PreservesOrder γ := fun _ _ _ => (ccw_apply_iff h).2

/-- Deck transformations are symmetries of the tessellation. -/
theorem deck_le_modular : T.deck ≤ modular := fun _ h =>
  mem_modular (preservesOrder_of_mem h) fun _ _ e => ((T.over_under e).map h).farey

theorem under_apply (h : γ ∈ T.deck) (x y : Cusp) : T.under (γ x) (γ y) = T.under x y := by
  by_cases e : Farey x y
  · exact ((T.over_under e).map h).under_eq
  · rw [under_of_not_farey e, under_of_not_farey (mt (modular.farey_iff (deck_le_modular h)).1 e)]

/-- A symmetry of the tessellation is a deck transformation as soon as it respects the covering at one edge. -/
theorem mem_deck_of_over (hγ : γ ∈ modular) (h : T.Over x y e) (h' : T.Over (γ x) (γ y) e) : γ ∈ T.deck := by
  refine ⟨fun _ _ _ => (modular.preservesOrder hγ).ccw_iff, fun u v e' => ?_⟩
  rw [over_iff, over_iff, modular.farey_iff hγ]
  refine and_congr_right fun uv => ?_
  rw [h.farey.induction (P := fun u v => T.under (γ u) (γ v) = T.under u v) (by rw [h.under_eq, h'.under_eq])
    (fun _ _ k ih => by rw [under_rev k, under_rev (k.map hγ), ih])
    (fun _ _ _ t ih => by rw [under_next t, under_next (t.map hγ), ih]) uv]

theorem mem_deck_iff (h : Farey x y) : γ ∈ T.deck ↔ γ ∈ modular ∧ T.under (γ x) (γ y) = T.under x y :=
  ⟨fun k => ⟨deck_le_modular k, under_apply k x y⟩,
    fun k => mem_deck_of_over k.1 (T.over_under h) (over_iff.2 ⟨h.map k.1, k.2⟩)⟩

/-- The deck group is transitive on the lifts of an edge. -/
theorem Over.exists_deck (h : T.Over x y e) (h' : T.Over u v e) : ∃ γ ∈ T.deck, γ x = u ∧ γ y = v := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h.farey.exists_modular h'.farey
  exact ⟨γ, mem_deck_of_over hγ h h', rfl, rfl⟩

theorem deck_ext (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) (ne : x ≠ y) (hx : γ x = δ x) (hy : γ y = δ y) : γ = δ :=
  modular.ext (deck_le_modular hγ) (deck_le_modular hδ) ne hx hy

theorem eq_one_of_mem_deck (h : γ ∈ T.deck) (ne : x ≠ y) (hx : γ x = x) (hy : γ y = y) : γ = 1 :=
  modular.eq_one (deck_le_modular h) ne hx hy

variable (T) in
/-- Every symmetry of the tessellation has a small power in the deck group. -/
theorem exists_pow_mem_deck (h : γ ∈ modular) : ∃ n, 0 < n ∧ n ≤ T.size ∧ γ ^ n ∈ T.deck := by
  obtain ⟨i, n, pos, le, eq⟩ := exists_repetition fun i => T.under ((γ ^ i) ⊤) ((γ ^ i) 0)
  refine ⟨n, pos, le, (mem_deck_iff (farey_base.map (pow_mem h i))).2 ⟨pow_mem h n, ?_⟩⟩
  simpa only [pow_add, Perm.mul_apply] using eq

/-! ## No torsion -/

/-- A deck transformation reverses no edge and rotates no triangle, so it takes some edge to one beyond it. -/
private theorem exists_beyond_of_mem (h : γ ∈ T.deck) : ∃ x y, Farey x y ∧ Beyond x y (γ x) (γ y) := by
  refine modular.exists_beyond (deck_le_modular h) (fun {x y} e k => ?_) fun {x y z} t k => ?_
  · exact T.rev_ne (T.under x y) (by rw [← under_rev e, ← under_apply h x y, k.1, k.2])
  · refine T.next_ne (T.under x y) ((under_next t).symm.trans ?_)
    rcases k with k | k
    · rw [← under_apply h x y, k.1, k.2]
    · rw [← under_apply h y z, k.1, k.2]

/-- The deck group has no torsion, since an edge that is moved strictly beyond itself never returns. -/
theorem eq_one_of_pow_eq_one (h : γ ∈ T.deck) {n : ℕ} (pos : 0 < n) (pow : γ ^ n = 1) : γ = 1 := by
  obtain ⟨x, y, e, le⟩ := exists_beyond_of_mem h
  have far (k : ℕ) : Beyond (γ x) (γ y) ((γ ^ (k + 1)) x) ((γ ^ (k + 1)) y) := by
    induction k with
    | zero => simpa using Beyond.refl _ _
    | succ k ih => exact pow_succ' γ (k + 1) ▸ (preservesOrder_of_mem h).beyond_iff.2 (le.trans ih)
  have back : Beyond (γ x) (γ y) x y := by simpa [Nat.sub_add_cancel pos, pow] using far (n - 1)
  have fixed : γ x = x ∧ γ y = y := by by_picture [e.ne, le, back]
  exact eq_one_of_mem_deck h e.ne fixed.1 fixed.2

/-- A cusp with a finite orbit under a deck transformation is fixed. -/
theorem apply_eq_of_pow_apply_eq (h : γ ∈ T.deck) {n : ℕ} (pos : 0 < n) (fixed : (γ ^ n) x = x) : γ x = x := by
  by_contra ne
  have pow := eq_one_of_mem_deck (pow_mem h n) ne
    (by rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, fixed]) fixed
  exact ne (eq_one_of_pow_eq_one h pos pow ▸ rfl)

/-- No deck transformation reverses a chord. -/
theorem eq_of_deck_swap (h : γ ∈ T.deck) (hx : γ x = y) (hy : γ y = x) : x = y :=
  (apply_eq_of_pow_apply_eq h two_pos (by rw [pow_two, Perm.mul_apply, hx, hy])).symm.trans hx

end Triangulation

end MappingClasses
