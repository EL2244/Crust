import SymmetricActions.FalseSymmetry
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.Pull

/-! # Exchanging and rotating clusters

What these permutations do to each point, and the fact that they can be computed in polynomial time. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity
open Function (Injective comp_apply)

section Values
variable {n ζ : ℕ} {a b c : Cluster n ζ} {p : Fin n}

/-- Two clusters without repeated or common points. -/
structure Apart (a b : Cluster n ζ) : Prop where
  left : Injective a
  right : Injective b
  ne : ∀ k l, a k ≠ b l

theorem Apart.symm (h : Apart a b) : Apart b a := ⟨h.right, h.left, fun k l => (h.ne l k).symm⟩

theorem exchange_comm (a b : Cluster n ζ) : exchange a b = exchange b a := by simp only [exchange, swap_comm]

theorem exchange_self (a : Cluster n ζ) : exchange a a = 1 :=
  List.prod_eq_one fun _ h => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; exact swap_self _

theorem swaps_apply_of_ne {l : List (Fin ζ)} (h : ∀ k ∈ l, a k ≠ p ∧ b k ≠ p) :
    (l.map fun k => Equiv.swap (a k) (b k)).prod p = p := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih h.2, swap_apply_of_ne_of_ne h.1.1.symm h.1.2.symm]

theorem exchange_apply_of_ne (ha : ∀ k, a k ≠ p) (hb : ∀ k, b k ≠ p) : exchange a b p = p :=
  swaps_apply_of_ne fun k _ => ⟨ha k, hb k⟩

theorem exchange_apply_left (h : Apart a b) (k : Fin ζ) : exchange a b (a k) = b k := by
  obtain ⟨l, l', split⟩ := List.append_of_mem (List.mem_finRange k)
  have once : k ∉ l ++ l' := (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 (split ▸ List.nodup_finRange ζ))).1
  rw [exchange, split, List.map_append, List.map_cons, List.prod_append, List.prod_cons, Perm.mul_apply, Perm.mul_apply,
    swaps_apply_of_ne (a := a) (b := b) (p := a k) (l := l')
      fun j hj => ⟨fun e => once (List.mem_append_right _ (h.left e ▸ hj)), (h.ne k j).symm⟩,
    swap_apply_left,
    swaps_apply_of_ne (a := a) (b := b) (p := b k) (l := l)
      fun j hj => ⟨h.ne j k, fun e => once (List.mem_append_left _ (h.right e ▸ hj))⟩]

theorem exchange_apply_right (h : Apart a b) (k : Fin ζ) : exchange a b (b k) = a k := by
  rw [exchange_comm, exchange_apply_left h.symm]

theorem exchange_apply_apart (ha : Apart a c) (hb : Apart b c) (k : Fin ζ) : exchange a b (c k) = c k :=
  exchange_apply_of_ne (ha.ne · k) (hb.ne · k)

theorem conj_exchange (g : Perm (Fin n)) (a b : Cluster n ζ) : g * exchange a b * g⁻¹ = exchange (g ∘ a) (g ∘ b) := by
  unfold exchange
  induction List.finRange ζ with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← ih, comp_apply, comp_apply, swap_apply_apply]
    simp [mul_assoc]

theorem rotation_apply_of_ne (ha : ∀ k, a k ≠ p) (hb : ∀ k, b k ≠ p) (hc : ∀ k, c k ≠ p) : rotation a b c p = p := by
  rw [rotation, Perm.mul_apply, exchange_apply_of_ne hb hc, exchange_apply_of_ne ha hb]

theorem rotation_apply_first (hab : Apart a b) (hac : Apart a c) (k : Fin ζ) : rotation a b c (a k) = b k := by
  rw [rotation, Perm.mul_apply, exchange_apply_apart hab.symm hac.symm, exchange_apply_left hab]

theorem rotation_apply_second (hac : Apart a c) (hbc : Apart b c) (k : Fin ζ) : rotation a b c (b k) = c k := by
  rw [rotation, Perm.mul_apply, exchange_apply_left hbc, exchange_apply_apart hac hbc]

theorem rotation_apply_third (hab : Apart a b) (hbc : Apart b c) (k : Fin ζ) : rotation a b c (c k) = a k := by
  rw [rotation, Perm.mul_apply, exchange_apply_right hbc, exchange_apply_right hab]

theorem Layout.Valid.apart_anchors {L : Layout n} (h : L.Valid) {i j : Fin 3} (ne : i ≠ j) :
    Apart (L.anchor i) (L.anchor j) :=
  ⟨fun _ _ e => (h.anchors _ _ _ _ e).2, fun _ _ e => (h.anchors _ _ _ _ e).2, fun _ _ e => ne (h.anchors _ _ _ _ e).1⟩

theorem Layout.mem_points {L : Layout n} : p ∈ L.points ↔ (∃ i k, L.anchor i k = p) ∨ ∃ V ∈ L.cells, p ∈ V := by
  simp only [points, Finset.mem_filter, Finset.mem_univ, true_and]

end Values

/-! ## Polynomial time -/

variable {α : Type} {e : α → Tree} {n ζ : α → ℕ} {u v w : ∀ a, Cluster (n a) (ζ a)} {F : ∀ a, Finset (Fin (n a))}
  {L : ∀ a, Layout (n a)}

@[ptime] theorem ptime_agrees {g : ∀ a, Perm (Fin (n a))} (hg : PTime e g) (hF : PTime e F) :
    PTime e fun a => agrees (g a) (F a) := by
  unfold agrees
  ptime

@[ptime] theorem ptime_exchange (hn : PTime e n) (hu : PTime e u) (hv : PTime e v) :
    PTime e fun a => exchange (u a) (v a) := by
  have hζ : PTime e ζ := .of_listed_fin hu.listed
  exact PTime.permProd (by ptime) (by ptime)

@[ptime] theorem ptime_rotation (hn : PTime e n) (hu : PTime e u) (hv : PTime e v) (hw : PTime e w) :
    PTime e fun a => rotation (u a) (v a) (w a) :=
  PTime.equivTrans (ptime_exchange hn hv hw) (ptime_exchange hn hu hv)

@[ptime] theorem ptime_layout {anchor : ∀ a, Fin 3 → Cluster (n a) (ζ a)} {cells : ∀ a, List (Finset (Fin (n a)))}
    (hζ : PTime e ζ) (ha : PTime e anchor) (hc : PTime e cells) (hF : PTime e F) :
    PTime e fun a => Layout.mk (ζ a) (anchor a) (cells a) (F a) := PTree.node (PTree.node hζ ha) (PTree.node hc hF)

@[ptime] theorem ptime_layout_ζ (h : PTime e L) : PTime e fun a => (L a).ζ := (PTree.fst h).fst
@[ptime] theorem ptime_layout_anchor (h : PTime e L) : PTime e fun a => (L a).anchor := (PTree.fst h).snd
@[ptime] theorem ptime_layout_cells (h : PTime e L) : PTime e fun a => (L a).cells := (PTree.snd h).fst
@[ptime] theorem ptime_layout_rest (h : PTime e L) : PTime e fun a => (L a).rest := (PTree.snd h).snd

@[ptime] theorem ptime_layout_points (hn : PTime e n) (h : PTime e L) : PTime e fun a => (L a).points := by
  unfold Layout.points
  ptime

@[ptime] theorem ptime_layout_claim {β : ∀ a, Cluster (n a) (L a).ζ} (hn : PTime e n) (h : PTime e L) (hβ : PTime e β)
    (hF : PTime e F) : PTime e fun a => (L a).claim (β a) (F a) := by
  unfold Layout.claim
  ptime

@[ptime] theorem ptime_layout_conclusion (hn : PTime e n) (h : PTime e L) : PTime e fun a => (L a).conclusion := by
  unfold Layout.conclusion
  ptime

end SymmetricActions
