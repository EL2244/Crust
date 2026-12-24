import Shared.Complexity.DataMovement.Concentrator

/-!
# A superconcentrator that finds its own routes

Some places of a list are senders, and equally many are receivers. Each sender's item is to reach some receiver, no matter
which. Following Pippenger, we first let a sender deliver to a receiver that is its neighbor in an expander. The senders and
receivers that remain have no edge between them, so they are few. A concentrator takes both to a list of half the length, where
the same is done again.
-/

noncomputable section
namespace Complexity
open Finset
set_option synthInstance.maxSize 1024

section Delivery
variable {I J Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Bits Y] {E : Finset (I × I)} {size : ℕ}

/-- No edge of `E` leads from a sender to a receiver. -/
def Apart (E : Finset (I × I)) (sender receiver : I → Bool) : Prop := ∀ p ∈ E, ¬(sender p.1 ∧ receiver p.2)

variable (Y) in
/-- A circuit of this size delivers all items, provided that senders and receivers are apart in `E`. -/
def Delivers (E : Finset (I × I)) (size : ℕ) : Prop :=
  ∃ f : (I → Bool) × (I → Bool) × (I → Y) → I → Y, HasCirc f size ∧
    ∀ sender receiver, marks sender = marks receiver → Apart E sender receiver →
      ∀ x i, sender i → ∃ j, receiver j ∧ f (sender, receiver, x) j = x i

omit [DecidableEq I] in
theorem Delivers.mono {size' : ℕ} (h : Delivers Y E size) (le : size ≤ size') : Delivers Y E size' :=
  h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem marks_update_false {m : I → Bool} {i : I} (h : m i) : marks (Function.update m i false) + 1 = marks m := by
  rw [marks, marks, ← card_erase_add_one (s := {j | m j}) (a := i) (by simpa using h)]
  congr 2
  ext j
  by_cases eq : j = i <;> simp [eq]

/-- If the edge `p` leads from a sender to a receiver, deliver along it, and leave these two out of the rest. -/
theorem Delivers.use_edge {p : I × I} (h : Delivers Y (insert p E) size) : Delivers Y E (size + (48 + 3 * len Y)) := by
  obtain ⟨f, circuit, delivers⟩ := h
  let Input := (I → Bool) × (I → Bool) × (I → Y)
  have test {B : Type} [Bits B] (g : Bool × Bool → B) :=
    (HasCirc.table g).comp_proj (f := fun z : Input => (z.1 p.1, z.2.1 p.2)) (by unfold Input; fun_prop)
  have rest := circuit.comp (((test fun b => b.1 && !b.2).prodMk (test fun b => b.2 && !b.1)).share (t := 0)
    (g := fun z => (Function.update z.1.1 p.1 z.2.1, Function.update z.1.2.1 p.2 z.2.2, z.1.2.2))
    (IsProj.hasCirc (by unfold Input; fun_prop)))
  have switch := ((test fun b => if b.1 ∧ b.2 then (1 : F2) else 0).comp_proj (IsProj.id (α := Input × (I → Y))).fst).ite
    (s := 0) (t := 0) (f := fun z => z.1.2.2 p.1) (g := fun z => z.2 p.2) (IsProj.hasCirc (by unfold Input; fun_prop))
    (IsProj.hasCirc (by fun_prop))
  have direct := switch.share (t := 0) (g := fun z : (Input × (I → Y)) × Y => Function.update z.1.2 p.2 z.2)
    (IsProj.hasCirc (by fun_prop))
  refine ⟨_, (rest.share direct).mono (by simp; omega), fun sender receiver balanced apart x i sends => ?_⟩
  by_cases used : sender p.1 ∧ receiver p.2
  · by_cases eq : i = p.1
    · exact ⟨p.2, used.2, by simp [used, eq]⟩
    obtain ⟨j, receives, arrives⟩ := delivers (Function.update sender p.1 false) (Function.update receiver p.2 false)
      (by have := marks_update_false used.1; have := marks_update_false used.2; omega)
      (fun q mem => by have := apart q; simp only [Function.update_apply]; rw [mem_insert] at mem; grind) x i
      (by rwa [Function.update_of_ne eq])
    have ne : j ≠ p.2 := by rintro rfl; simp at receives
    exact ⟨j, by rwa [Function.update_of_ne ne] at receives, by simpa [used, ne] using arrives⟩
  · have same : (sender p.1 && !receiver p.2) = sender p.1 ∧ (receiver p.2 && !sender p.1) = receiver p.2 := by grind
    simpa only [same.1, same.2, ite_eq_right used, ite_eq_right (zero_ne_one (α := F2)), Function.update_eq_self] using
      delivers sender receiver balanced (forall_mem_insert .. |>.2 ⟨used, apart⟩) x i sends

theorem Delivers.use_edges (h : Delivers Y E size) : Delivers Y (∅ : Finset (I × I)) (size + #E * (48 + 3 * len Y)) := by
  induction E using Finset.induction generalizing size with
  | empty => exact h.mono (Nat.le_add_right ..)
  | insert p E new ih => exact (ih h.use_edge).mono (by rw [card_insert_of_notMem new]; grind)

omit [DecidableEq I] in
/-- Concentrate the senders and the receivers, deliver in the short list, and send the items back to the receivers. -/
theorem Delivers.of_concentrator {C : Concentrator I J} {c : ℕ} (short : Delivers Y (∅ : Finset (J × J)) size)
    (works : ∀ sender receiver, marks sender = marks receiver → Apart E sender receiver → C.Works sender ∧ C.Works receiver)
    (occupied : HasCirc C.occupied c) (forth : HasCirc (fun (z : (I → Bool) × (I → Y)) j => z.2 (C.source z.1 j)) c)
    (back : HasCirc (fun (z : (I → Bool) × (J → Y)) i => z.2 (C.target z.1 i)) c) : Delivers Y E (size + 4 * c) := by
  obtain ⟨f, circuit, delivers⟩ := short
  have inner := circuit.comp (α := (I → Bool) × (I → Bool) × (I → Y)) <| (occupied.comp_proj IsProj.id.fst).prodMk <|
    (occupied.comp_proj IsProj.id.snd.fst).prodMk (forth.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.snd))
  refine ⟨_, (back.comp ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk inner)).mono (by omega),
    fun sender receiver balanced apart x i sends => ?_⟩
  obtain ⟨senders, receivers⟩ := works sender receiver balanced apart
  obtain ⟨j, receives, arrives⟩ := delivers (C.occupied sender) (C.occupied receiver)
    (by rw [senders.marks_occupied, receivers.marks_occupied, balanced]) (by simp [Apart]) (fun j => x (C.source sender j)) _
    (senders.occupied_target sends)
  obtain ⟨marked, returns⟩ := Bool.and_eq_true_iff.1 receives
  exact ⟨_, marked, by simp only [of_decide_eq_true returns, arrives, senders i sends]⟩

end Delivery

/-- A graph with a linear number of edges, in which two equal sets with no edge between them are small. -/
theorem exists_graph_apart_small (c : ℕ) : ∃ D, ∀ n, ∃ E : Finset (Fin n × Fin n), #E ≤ D * n ∧
    ∀ sender receiver, marks sender = marks receiver → Apart E sender receiver → c * marks sender ≤ n := by
  obtain ⟨D, pos, expanders⟩ := exists_isExpandingFamily.{0} (ε := 1 / (c + 1)) (by positivity)
  have : NeZero D := ⟨pos.ne'⟩
  refine ⟨D, fun n => ?_⟩
  obtain ⟨π, expanding⟩ := expanders (Fin n)
  refine ⟨univ.image fun x : Fin D × Fin n => (x.2, π x.1 x.2), card_image_le.trans (by simp),
    fun sender receiver balanced apart => not_lt.1 fun large => ?_⟩
  have lt : 1 / (c + 1) * (n : ℝ) < marks sender := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    exact_mod_cast large.trans_le (by grind)
  obtain ⟨i, v, sends, receives⟩ := expanding.exists_edge (S := {v | sender v}) (T := {v | receiver v}) <| by
    change _ < (marks sender : ℝ) * marks receiver
    rw [← balanced, Fintype.card_fin, sq]
    exact mul_self_lt_mul_self (by positivity) lt
  exact apart (v, π i v) (mem_image.2 ⟨(i, v), mem_univ _, rfl⟩) ⟨(mem_filter.1 sends).2, (mem_filter.1 receives).2⟩

/-- Switches that move words move items of any type of that length. -/
theorem HasCirc.move_items {M I J Y : Type} [Bits M] [Fintype I] [Fintype J] [Bits Y] {φ : M → J → I} {size : ℕ}
    (h : HasCirc (fun (z : M × (I → Fin (len Y) → F2)) j => z.2 (φ z.1 j)) size) :
    HasCirc (fun (z : M × (I → Y)) j => z.2 (φ z.1 j)) size := by
  have σ : Idx Y ≃ Fin (len Y) := Fintype.equivFinOfCardEq card_idx
  obtain ⟨n, le, wires, added, outputs⟩ := h.comp_proj (f := fun z : M × (I → Y) => (z.1, fun i b => bit (σ.symm b) (z.2 i)))
    (by fun_prop)
  refine ⟨n, le, wires, added, fun ⟨j, b⟩ => ?_⟩
  obtain ⟨b, rfl⟩ := σ.symm.surjective b
  exact outputs ⟨j, b, ()⟩

/-- The size of the concentrators' circuits, without the claim that they can be written quickly. -/
theorem IsHalving.hasCirc {C : ∀ r, Concentrator (Fin (2 ^ (r + 1))) (Fin (2 ^ r))} {c : ℕ} (halving : IsHalving C c) :
    ∃ K, ∀ (r : ℕ) (Y : Type) [Bits Y], let size := K * (2 ^ r * (r + 1 + len Y) + 1)
      HasCirc (C r).occupied size ∧ HasCirc (fun (z : _ × (_ → Y)) j => z.2 ((C r).source z.1 j)) size ∧
        HasCirc (fun (z : _ × (_ → Y)) i => z.2 ((C r).target z.1 i)) size := by
  have both : PTime (budgetOn enc Prod.fst) fun a : ℕ × ℕ => a := ptree_budgetOn
  obtain ⟨target, source⟩ := halving.steers both.fst ptime_budgetOn.pbound
  obtain ⟨K₁, occupied⟩ := (UCircO.occupied ptime_budgetOn both.fst (fun _ => le_rfl) target source).hasCirc
  obtain ⟨K₂, forth⟩ := (source (fun a => Fin a.2 → F2) (by ptime)).hasCirc
  obtain ⟨K₃, back⟩ := (target (fun a => Fin a.2 → F2) (by ptime)).hasCirc
  obtain ⟨K, le₁, le₂, le₃⟩ : ∃ K, K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K := ⟨K₁ + K₂ + K₃, by omega⟩
  refine ⟨K, fun r Y _ => ⟨?_, ?_, ?_⟩⟩
  · exact (occupied (r, 0)).mono (Nat.mul_le_mul le₁ (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))))
  · exact .move_items (φ := (C r).source) ((forth (r, len Y)).mono (Nat.mul_le_mul le₂ (by simp)))
  · exact .move_items (φ := (C r).target) ((back (r, len Y)).mono (Nat.mul_le_mul le₃ (by simp)))

/-- **Delivery** among `2 ^ r` places takes a constant number of gates for each bit, if the items have at least `r` bits. -/
theorem exists_delivers : ∃ K, ∀ (r : ℕ) (Y : Type) [Bits Y],
    Delivers Y (∅ : Finset (Fin (2 ^ r) × Fin (2 ^ r))) (K * (2 ^ r * (r + len Y))) := by
  obtain ⟨C, c, halving⟩ := exists_isHalving
  obtain ⟨K, circuits⟩ := halving.hasCirc
  obtain ⟨D, graphs⟩ := exists_graph_apart_small (2 * c)
  refine ⟨8 * K + 96 * D, fun r Y _ => ?_⟩
  induction r with
  | zero =>
    refine ⟨fun z => z.2.2, IsProj.hasCirc (by fun_prop), fun sender receiver balanced _ x i sends => ?_⟩
    obtain ⟨j, receives⟩ : ({j | receiver j} : Finset _).Nonempty :=
      card_pos.1 ((card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, sends⟩⟩).trans_eq balanced)
    exact ⟨j, (mem_filter.1 receives).2, congrArg x (Fin.ext (by omega))⟩
  | succ r ih =>
    obtain ⟨E, few, small⟩ := graphs (2 ^ (r + 1))
    obtain ⟨occupied, forth, back⟩ := circuits r Y
    refine (ih.of_concentrator (E := E) (fun sender receiver balanced apart => ?_) occupied forth back).use_edges.mono ?_
    · have sparse : c * marks sender ≤ 2 ^ r := by have := small sender receiver balanced apart; grind
      exact ⟨halving.works r _ sparse, halving.works r _ (balanced ▸ sparse)⟩
    · have edges := Nat.mul_le_mul_right (48 + 3 * len Y) few
      have constant := Nat.le_mul_of_pos_right K (Nat.two_pow_pos r)
      generalize #E = e at edges
      rw [pow_succ] at edges ⊢
      generalize 2 ^ r = n at edges constant
      clear * - edges constant
      grind

end Complexity
