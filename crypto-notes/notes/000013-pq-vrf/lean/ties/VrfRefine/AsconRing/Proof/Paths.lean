import Vrf.Ring.Statement.Code
import Vrf.Vole.Proof.Val
/-! # The model's tree, read by places -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math

variable {hid : Leaf → Prop} {p q : ℕ}
theorem Under.rfl (p : ℕ) : Under p p := ⟨0, by simp⟩
theorem Under.trans {r : ℕ} (a : Under p q) (b : Under q r) : Under p r := by
  obtain ⟨k, rfl⟩ := a; obtain ⟨l, rfl⟩ := b; exact ⟨l + k, by rw [pow_add, Nat.div_div_eq_div_mul]⟩
theorem under_half (q : ℕ) : Under (q / 2) q := ⟨1, by simp⟩
theorem under_of_ne (a : Under p q) (h : q ≠ p) : Under p (q / 2) := by
  obtain ⟨_ | k, rfl⟩ := a
  · simp at h
  · exact ⟨k, by rw [pow_succ', Nat.div_div_eq_div_mul]⟩
/-- A hidden leaf lies below p. -/
def Hid (hid : Leaf → Prop) (p : ℕ) : Prop := ∃ x, hid x ∧ Under p (spotOf x)
theorem Hid.up (h : Hid hid q) (a : Under p q) : Hid hid p := let ⟨x, u, v⟩ := h; ⟨x, u, Under.trans a v⟩
theorem clear_iff (hp : 0 < p) (h : p < 45056) : (∀ x ∈ (heap p).leaves, ¬ hid x) ↔ ¬ Hid hid p := by
  simp only [mem_leaves hp h, Hid, not_exists, not_and]; exact ⟨fun a x u v => a x v u, fun a x u v => a x v u⟩
theorem heap_leaf (h : 22528 ≤ p) : heap p = .leaf (leafAt p) := by rw [heap, if_neg (by omega)]
theorem hid_leaf (h : 22528 ≤ p) (h' : p < 45056) : hid (leafAt p) ↔ Hid hid p := by
  have := clear_iff (hid := hid) (by omega) h'
  rw [heap_leaf h] at this; simpa [Tr.leaves, not_iff_not] using this
theorem heap_ind {P : ℕ → Prop} (node : ∀ p, 0 < p → p < 22528 → P (2 * p) → P (2 * p + 1) → P p)
    (leaf : ∀ p, 22528 ≤ p → p < 45056 → P p) (hp : 0 < p) (h : p < 45056) : P p := by
  induction hk : 45056 - p using Nat.strongRecOn generalizing p with | ind k ih =>
  by_cases c : p < 22528
  · exact node p hp c (ih _ (by omega) (by omega) (by omega) rfl) (ih _ (by omega) (by omega) (by omega) rfl)
  · exact leaf p (by omega) h
theorem spots_node (hp : 0 < p) (h : p < 22528) : spots hid (heap p) =
    if Hid hid p then spots hid (heap (2 * p)) ++ spots hid (heap (2 * p + 1)) else [p] := by
  have := clear_iff (hid := hid) hp (by omega)
  rw [heap_node ⟨hp, h⟩ rfl rfl] at this ⊢
  rw [spots]; simp only [this, ite_not]
theorem spots_leaf (h : 22528 ≤ p) (h' : p < 45056) : spots hid (heap p) = if Hid hid p then [] else [p] := by
  rw [heap_leaf h, spots, spotOf_leafAt h h']; simp only [hid_leaf h h']
theorem mem_spots (hp : 0 < p) (h : p < 45056) :
    q ∈ spots hid (heap p) ↔ Under p q ∧ q < 45056 ∧ ¬ Hid hid q ∧ (q = p ∨ Hid hid (q / 2)) := by
  have one : ∀ p < 45056, ¬ Hid hid p → (q ∈ [p] ↔ Under p q ∧ q < 45056 ∧ ¬ Hid hid q ∧ (q = p ∨ Hid hid (q / 2))) := fun p h c =>
    List.mem_singleton.trans ⟨fun e => e ▸ ⟨Under.rfl _, e ▸ h, e ▸ c, .inl rfl⟩,
      fun ⟨u, _, _, v⟩ => by_contra fun e => c ((v.resolve_left e).up (under_of_ne u e))⟩
  refine heap_ind (P := fun p => q ∈ spots hid (heap p) ↔ Under p q ∧ q < 45056 ∧ ¬ Hid hid q ∧ (q = p ∨ Hid hid (q / 2)))
    (fun p hp h a b => ?_) (fun p h h' => ?_) hp h
  · rw [spots_node hp h]; split
    · rename_i c
      refine List.mem_append.trans ((or_congr a b).trans ⟨?_, fun ⟨u, l, n, v⟩ => ?_⟩)
      · rintro (⟨u, l, n, v⟩ | ⟨u, l, n, v⟩) <;>
          exact ⟨u.up (by omega), l, n, .inr (v.elim (fun e => (show p = q / 2 by omega) ▸ c) id)⟩
      · have e : q ≠ p := fun e => n (e ▸ c)
        exact (u.split.resolve_left e).imp (⟨·, l, n, .inr (v.resolve_left e)⟩) (⟨·, l, n, .inr (v.resolve_left e)⟩)
    · exact one p (by omega) ‹_›
  · rw [spots_leaf h h']; split
    · rename_i c
      refine iff_of_false (by simp) fun ⟨u, l, n, _⟩ => ?_
      rcases u.split with e | u | u
      · exact n (e ▸ c)
      all_goals have := u.le; omega
    · exact one p h' ‹_›
theorem nodup_spots (hp : 0 < p) (h : p < 45056) : (spots hid (heap p)).Nodup := by
  refine heap_ind (P := fun p => (spots hid (heap p)).Nodup) (fun p hp h a b => ?_) (fun p h h' => ?_) hp h
  · rw [spots_node hp h]; split
    · exact a.append b fun q u v => Under.apart hp ((mem_spots (by omega) (by omega)).1 u).1 ((mem_spots (by omega) (by omega)).1 v).1
    · simp
  · rw [spots_leaf h h']; split <;> simp
theorem count_eq (t : Tr ℕ Leaf) : t.count hid = (spots hid t).length := by
  induction t with
  | leaf x => rw [Tr.count, spots]; split <;> simp
  | node p l r a b => rw [Tr.count, spots]; split <;> simp [a, b]

/-- The leaves that a challenge hides. -/
abbrev hides (c : G.Chal) : Leaf → Prop := fun x => x.2 = Gadget.part c x.1
theorem opened_eq (c : G.Chal) : opened c = spots (hides c) (heap 1) := by
  rw [spots_node (by omega) (by omega), if_pos ⟨⟨0, Gadget.part c 0⟩, rfl, under_one (by unfold spotOf; omega)⟩]; rfl
theorem nodup_opened (c : G.Chal) : (opened c).Nodup := opened_eq c ▸ nodup_spots one_pos (by omega)
theorem mem_opened {c : G.Chal} : q ∈ opened c ↔ 2 ≤ q ∧ q < 45056 ∧ ¬ Hid (hides c) q ∧ Hid (hides c) (q / 2) := by
  have h1 : Hid (hides c) 1 := ⟨⟨0, Gadget.part c 0⟩, rfl, under_one (by unfold spotOf; omega)⟩
  rw [opened_eq, mem_spots one_pos (by omega)]
  refine ⟨fun ⟨u, l, n, v⟩ => ?_, fun ⟨u, l, n, v⟩ => ⟨under_one (by omega), l, n, .inr v⟩⟩
  have e : q ≠ 1 := fun e => n (e ▸ h1)
  exact ⟨by have := u.le; omega, l, n, v.resolve_left e⟩
theorem spot_eq (c : G.Chal) (p : G.Pos) : Gadget.spot c p = c ⟨p, trivial⟩ := dif_pos trivial
theorem part_chal (n : ℕ) (i : Fin 11) : Gadget.part (chal n 0) i = idx (n >>> (11 * i.val)) := funext fun t => by
  rw [Gadget.part, Gadget.cutAt, spot_eq]; simp [chal, idx, bit, Nat.testBit_shiftRight]

section Seeds
variable {Z S : Type} {V : Z → Type} [Fintype S] [Inhabited S] (g : (z : Z) → V z) (X : ℕ → S → Prog Z V (S × S)) (ν : ℕ → S)
/-- Below p, each node of ν has the children that the oracle gives. -/
def Kids (p : ℕ) : Prop := ∀ q, Under p q → q < 22528 → val g (X q (ν q)) = (ν (2 * q), ν (2 * q + 1))
variable {g X ν}
theorem Kids.down (h : Kids g X ν p) (u : Under p q) : Kids g X ν q := fun r v => h r (Under.trans u v)
theorem under_left (p : ℕ) : Under p (2 * p) := ⟨1, by simp⟩
theorem under_right (p : ℕ) : Under p (2 * p + 1) := ⟨1, by simp; omega⟩
theorem val_grow (hp : 0 < p) (h : p < 45056) : Kids g X ν p →
    val g ((heap p).grow X (ν p)) = (heap p).leaves.map fun x => (x, ν (spotOf x)) := by
  refine heap_ind (P := fun p => Kids g X ν p → val g ((heap p).grow X (ν p)) = (heap p).leaves.map fun x => (x, ν (spotOf x)))
    (fun p hp h a b k => ?_) (fun p h h' _ => ?_) hp h
  · rw [heap_node ⟨hp, h⟩ rfl rfl]
    simp only [Tr.grow, Tr.leaves, val_bind, val_pure, k p (Under.rfl p) h, a (k.down (under_left p)), b (k.down (under_right p)),
      List.map_append]
  · rw [heap_leaf h]; simp [Tr.grow, Tr.leaves, spotOf_leafAt h h']
theorem val_reveal (hp : 0 < p) (h : p < 45056) : Kids g X ν p →
    val g ((heap p).reveal X hid (ν p)) = (spots hid (heap p)).map ν := by
  refine heap_ind (P := fun p => Kids g X ν p → val g ((heap p).reveal X hid (ν p)) = (spots hid (heap p)).map ν)
    (fun p hp h a b k => ?_) (fun p h h' _ => ?_) hp h
  · rw [heap_node ⟨hp, h⟩ rfl rfl, Tr.reveal, spots]; split
    · rfl
    · simp only [val_bind, val_pure, k p (Under.rfl p) h, a (k.down (under_left p)), b (k.down (under_right p)), List.map_append]
  · rw [heap_leaf h, Tr.reveal, spots, spotOf_leafAt h h']; split <;> rfl
theorem val_regrow (hp : 0 < p) (h : p < 45056) : ∀ o, (∀ q ∈ spots hid (heap p), Kids g X ν q) →
    val g ((heap p).regrow X hid ((spots hid (heap p)).map ν ++ o)) =
      some (((heap p).leaves.filter (¬ hid ·)).map fun x => (x, ν (spotOf x)), o) := by
  refine heap_ind (P := fun p => ∀ o, (∀ q ∈ spots hid (heap p), Kids g X ν q) →
    val g ((heap p).regrow X hid ((spots hid (heap p)).map ν ++ o)) =
      some (((heap p).leaves.filter (¬ hid ·)).map fun x => (x, ν (spotOf x)), o)) (fun p hp h a b o k => ?_) (fun p h h' o _ => ?_) hp h
  · have gr := val_grow (g := g) (X := X) (ν := ν) hp (by omega)
    rw [heap_node ⟨hp, h⟩ rfl rfl] at k gr ⊢
    rw [spots] at k; rw [Tr.regrow, spots]; split
    · rename_i c
      rw [if_pos c] at k
      rw [List.filter_eq_self.2 (by simpa using c), ← gr (k p (by simp))]; simp
    · rename_i c
      rw [if_neg c] at k
      simp only [List.map_append, List.append_assoc, val_bind, a _ fun q u => k q (List.mem_append_left _ u),
        b _ fun q u => k q (List.mem_append_right _ u), val_pure, Tr.leaves, List.filter_append]
  · rw [heap_leaf h, Tr.regrow, spots]; by_cases c : hid (leafAt p) <;> simp [c, Tr.leaves]
theorem lookup_map {ι β : Type} [BEq ι] [LawfulBEq ι] {l : List ι} {x : ι} (f : ι → β) (h : x ∈ l) :
    (l.map fun y => (y, f y)).lookup x = some (f x) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : x = a
    · subst e; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact ih ((List.mem_cons.1 h).resolve_left e)
end Seeds
end VrfRefine.AsconRing
