import MappingClasses.Curves.Stabilizer

/-!
# Tracks

Colour the cusps in two colours, `A` and its complement. The edges with one end of each colour line up like the rungs of
a ladder along *tracks*, which pass from triangle to triangle. Suppose that the peripheral loops preserve the colouring,
that its translates are nested, and that only finitely many of them separate any two given cusps. Then a track that does
not merely go around a puncture closes up in the surface without crossing itself. This is Dunwoody's way of finding a
curve.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A closed path that does not cross itself runs around a curve one or more times. -/
private theorem Triangulation.exists_isCurve_pow (T : Triangulation) {δ : Perm Cusp} (mem : δ ∈ T.deck)
    (hδ : IsHyperbolic δ) (simple : ∀ γ ∈ T.deck, ¬ Crosses δ (γ * δ * γ⁻¹)) :
    ∃ τ, T.IsCurve τ ∧ ∃ n : ℕ, 0 < n ∧ τ ^ n = δ := by
  obtain ⟨τ, mem', n, pos, root, generates⟩ := T.exists_root mem hδ
  have ne (z : Cusp) : τ z ≠ z := fun h => hδ.apply_ne z (root ▸ Perm.pow_apply_eq_self_of_apply_eq_self h n)
  have hτ := T.isHyperbolic mem' ne
  have left : leftOf τ = leftOf δ := by rw [← root, hτ.leftOf_pow pos]
  refine ⟨τ, ⟨mem', ne, fun σ mem m eq => ?_, fun γ hγ crosses => simple γ hγ ?_⟩, n, pos, root⟩
  · have hσ := T.isHyperbolic mem fun z h => ne z (eq ▸ Perm.pow_apply_eq_self_of_apply_eq_self h m)
    have pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact ne ⊤ (by simp [← eq]))
    obtain ⟨k, rfl⟩ := generates σ mem fun z => by rw [← left, ← eq, hσ.leftOf_pow pos, hσ.apply_mem_leftOf]
    have : k * m = 1 := hτ.zpow_injective (by simpa [zpow_mul] using eq)
    exact_mod_cast Int.eq_one_of_mul_eq_one_left (by omega) this
  · simpa only [Crosses, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, conj_inv,
      leftOf_conj (preservesOrder_of_mem hγ), hδ.leftOf_inv, hτ.leftOf_inv, left] using crosses

namespace Systole

open Triangulation

/-- Two sets are nested, up to complements: one of the four regions of their Venn diagram is empty. -/
def AreNested {α : Type} (V W : Set α) : Prop :=
  (V ∩ W).Nonempty → (V ∩ Wᶜ).Nonempty → (Vᶜ ∩ W).Nonempty → ¬ (Vᶜ ∩ Wᶜ).Nonempty

variable {T : Triangulation} {A B : Set Cusp} {β γ δ : Perm Cusp} {a b c d x y z : Cusp} {E F F' : Chord}

/-! ## Paths of one colour -/

/-- A path of edges leads from one cusp to the other within `A`. -/
def Joined (A : Set Cusp) : Cusp → Cusp → Prop := Relation.ReflTransGen fun x y => Farey x y ∧ x ∈ A ∧ y ∈ A

theorem Joined.mem (h : Joined A a b) (ha : a ∈ A) : b ∈ A := by
  induction h with
  | refl => exact ha
  | tail _ edge => exact edge.2.2

theorem Joined.map (h : Joined A a b) (hγ : γ ∈ modular) (maps : ∀ x ∈ A, γ x ∈ B) : Joined B (γ a) (γ b) :=
  Relation.ReflTransGen.lift γ (fun _ _ ⟨edge, hx, hy⟩ => ⟨edge.map hγ, maps _ hx, maps _ hy⟩) a b h

/-- Paths of edges can cross only at a cusp. -/
theorem Joined.inter_nonempty (h : Joined A a b) (h' : Joined B c d) (hc : c ∈ B) (linked : Linked a b c d) :
    (A ∩ B).Nonempty := by
  refine by_contra fun apart => absurd linked ?_
  have ne {x y : Cusp} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y := fun eq => apart ⟨x, hx, eq ▸ hy⟩
  clear linked
  have edge {x y : Cusp} (edge : Farey x y ∧ x ∈ A ∧ y ∈ A) : ¬ Linked x y c d := by
    induction h' with
    | refl => exact fun h => h.ne_right rfl
    | tail _ e ih => by_picture [ih, ne edge.2.1 e.2.1, ne edge.2.2 e.2.1, edge.1.not_linked e.1]
  induction h with
  | refl => exact fun h => h.ne_left rfl
  | tail _ e ih => by_picture [ih, ne e.2.1 hc, ne e.2.1 (h'.mem hc), edge e]

/-- The set `A` is invariant under `δ`, and contains an infinite path along which `δ` translates. -/
structure Accompanies (A : Set Cusp) (δ : Perm Cusp) : Prop where
  invariant : ∀ x, δ x ∈ A ↔ x ∈ A
  joined : ∃ x ∈ A, Joined A x (δ x)

open MulAction in
theorem zpow_apply_mem (invariant : ∀ x, δ x ∈ A ↔ x ∈ A) (k : ℤ) (x : Cusp) : (δ ^ k) x ∈ A ↔ x ∈ A :=
  mem_stabilizer_set.1 (zpow_mem ((mem_stabilizer_set (a := δ)).2 invariant) k) x

theorem Accompanies.conj (h : Accompanies A δ) (hγ : γ ∈ modular) : Accompanies (⇑γ⁻¹ ⁻¹' A) (γ * δ * γ⁻¹) :=
  let ⟨x, hx, joined⟩ := h.joined
  ⟨fun x => by simpa using h.invariant _, γ x, by simpa using hx,
    by simpa using joined.map (B := ⇑γ⁻¹ ⁻¹' A) hγ (by simp)⟩

/-- If two axes cross, then sets that accompany them meet. -/
theorem Accompanies.inter_nonempty (h : Accompanies A β) (h' : Accompanies B δ) (hβ : IsHyperbolic β) (hδ : δ ∈ T.deck)
    (crosses : Crosses β δ) : (A ∩ B).Nonempty := by
  obtain ⟨x, hx, path⟩ := h.joined
  obtain ⟨y, hy, path'⟩ := h'.joined
  obtain ⟨j, separates⟩ := crosses.exists_separates hβ hδ y
  replace path' := path'.map (deck_le_modular (zpow_mem hδ j)) fun x => (zpow_apply_mem h'.invariant j x).2
  replace hy := (zpow_apply_mem h'.invariant j y).2 hy
  generalize (δ ^ j) y = c, (δ ^ j) (δ y) = d at *
  have meets {c d : Cusp} (hc : c ∈ leftOf β) (hd : d ∉ leftOf β) :
      ∃ k : ℤ, (c = (β ^ k) x ∨ d = (β ^ k) x) ∨ Linked c d ((β ^ k) x) ((β ^ k) (β x)) := by
    by_cases side : x ∈ leftOf β
    exacts [(hβ.exists_linked_left side hc hd).imp fun _ => .imp_left .inl,
      (hβ.exists_linked_right side hc hd).imp fun _ => .imp_left .inr]
  obtain ⟨k, (rfl | rfl) | linked⟩ :
      ∃ k : ℤ, (c = (β ^ k) x ∨ d = (β ^ k) x) ∨ Linked c d ((β ^ k) x) ((β ^ k) (β x)) := by
    by_cases hc : c ∈ leftOf β
    · exact meets hc fun hd => separates (iff_of_true hc hd)
    · exact (meets (not_not.1 fun hd => separates (iff_of_false hc hd)) hc).imp fun _ => .imp .symm .swap_left
  · exact ⟨_, (zpow_apply_mem h.invariant k x).2 hx, hy⟩
  · exact ⟨_, (zpow_apply_mem h.invariant k x).2 hx, path'.mem hy⟩
  · exact (path.map (zpow_mem hβ.mem_modular k) fun x => (zpow_apply_mem h.invariant k x).2).inter_nonempty path' hy
      linked.symm

/-! ## Following a track -/

/-- The edge leads out of `A`. Each of its ends has a neighbour of its own colour, so that the track through it does not
merely go around a puncture. -/
structure IsRung (A : Set Cusp) (E : Chord) : Prop where
  farey : Farey E.1 E.2
  mem : E.1 ∈ A
  notMem : E.2 ∉ A
  left : ∃ r ∈ A, Farey E.1 r
  right : ∃ r ∉ A, Farey E.2 r

/-- The track leads from the rung `E` to the rung `F`. -/
structure Leads (A : Set Cusp) (E F : Chord) : Prop where
  rung : IsRung A F
  beyond : Beyond E.1 E.2 F.1 F.2
  left : Joined A E.1 F.1
  right : Joined Aᶜ E.2 F.2

theorem Leads.trans (h : Leads A E F) (h' : Leads A F F') : Leads A E F' :=
  ⟨h'.rung, h.beyond.trans h'.beyond, h.left.trans h'.left, h.right.trans h'.right⟩

/-- If each colour contains an edge, then there is a rung. It lies where the colour that prevails in a triangle
changes. -/
theorem exists_isRung (inside : Farey a b) (ha : a ∈ A) (hb : b ∈ A) (outside : Farey c d) (hc : c ∉ A) (hd : d ∉ A) :
    ∃ E, IsRung A E := by
  by_contra none
  have := inside.induction (P := fun x y => ∀ z, FareyTriangle x y z → x ∈ A ∧ y ∈ A ∨ z ∈ A ∧ (x ∈ A ∨ y ∈ A))
    (fun _ _ => .inl ⟨ha, hb⟩) (fun x y edge ih z t => ?_) (fun x y z t ih w t' => ?_) outside _ outside.triangle
  · tauto
  · have s := edge.triangle
    obtain both | ⟨mem, one⟩ := ih _ s
    · exact .inl both.symm
    refine or_iff_not_imp_left.2 fun both => ⟨by_contra fun hz => none ?_, one.symm⟩
    obtain hx | hy := one
    · exact ⟨(x, y), edge, hx, (both ⟨·, hx⟩), ⟨_, mem, s.2.2.1.symm⟩, z, hz, t.2.2.1.symm⟩
    · exact ⟨(y, x), edge.symm, hy, (both ⟨hy, ·⟩), ⟨_, mem, s.2.1⟩, z, hz, t.2.1⟩
  · obtain rfl := t.rotate.unique t'
    have := ih z t
    tauto

theorem IsRung.step (h : IsRung A (x, y)) (t : FareyTriangle x y z) :
    Leads A (x, y) (z, y) ∨ Leads A (x, y) (x, z) := by
  by_cases hz : z ∈ A
  · exact .inl ⟨⟨t.2.1.symm, hz, h.notMem, ⟨x, h.mem, t.2.2.1⟩, h.right⟩, ⟨.inl rfl, .inr t.ccw.rotate⟩,
      .single ⟨t.2.2.1.symm, h.mem, hz⟩, .refl⟩
  · exact .inr ⟨⟨t.2.2.1.symm, h.mem, hz, h.left, y, h.notMem, t.2.1.symm⟩, ⟨.inr t.ccw.rotate, .inl rfl⟩,
      .refl, .single ⟨t.2.1, h.notMem, hz⟩⟩

/-- The track leaves every cusp behind, or reaches it. -/
theorem IsRung.exists_past (h : IsRung A E) (b : Cusp) : ∃ F, Leads A E F ∧ ¬ Ccw F.1 F.2 b := by
  by_cases hb : Ccw E.1 E.2 b
  swap
  · exact ⟨E, ⟨h, .refl .., .refl, .refl⟩, hb⟩
  refine Farey.induction_towards (P := fun x y => IsRung A (x, y) → ∃ F, Leads A (x, y) F ∧ ¬ Ccw F.1 F.2 b)
    (fun x y t h => ?_) (fun x y z t side ih h => ?_) (fun x y z t side ih h => ?_) h.farey hb h
  · exact (h.step t).elim (⟨_, ·, not_ccw_self_outer⟩) (⟨_, ·, not_ccw_self_right⟩)
  · exact (h.step t).elim (⟨_, ·, show ¬ Ccw z y b by by_picture [t.ccw, side]⟩)
      fun leads => (ih leads.rung).imp fun _ => .imp_left leads.trans
  · exact (h.step t).elim (fun leads => (ih leads.rung).imp fun _ => .imp_left leads.trans)
      (⟨_, ·, show ¬ Ccw x z b by by_picture [t.ccw, side]⟩)

section
variable (loops : ∀ p x, T.loop p x ∈ A ↔ x ∈ A)
include loops

/-- The track moves on at both ends of its rungs. -/
theorem IsRung.exists_ahead (h : IsRung A E) : ∃ F, Leads A E F ∧ Ccw E.2 F.2 F.1 ∧ Ccw E.2 F.1 E.1 := by
  have turned {p r : Cusp} (edge : Farey p r) (k : ℤ) : Farey p ((T.loop p ^ k) r) := by
    simpa only [Perm.zpow_apply_eq_self_of_apply_eq_self (T.loop_apply_self p)] using
      edge.map (deck_le_modular (zpow_mem (T.loop_mem p) k))
  obtain ⟨r, hr, edge⟩ := h.left
  obtain ⟨i, ahead⟩ : ∃ i : ℤ, Ccw E.1 E.2 ((T.loop E.1 ^ i) r) :=
    (T.exists_floor_loop edge.ne.symm h.farey.ne.symm).elim fun _ h => ⟨_, h.2⟩
  obtain ⟨F, leads, past⟩ := h.exists_past ((T.loop E.1 ^ i) r)
  rw [← zpow_apply_mem (loops E.1) i] at hr
  have left : F.1 ≠ E.1 := by
    by_picture [ahead, ne_of_mem_of_not_mem hr leads.rung.notMem, past, leads.rung.farey.ne,
      mt (Joined.inter_nonempty (.single ⟨turned edge i, h.mem, hr⟩) leads.right h.notMem) fun ⟨_, h, h'⟩ => h' h]
  obtain ⟨s, hs, edge⟩ := leads.rung.right
  obtain ⟨j, ahead⟩ : ∃ j : ℤ, Ccw F.2 ((T.loop F.2 ^ j) s) F.1 :=
    (T.exists_floor_loop edge.ne.symm leads.rung.farey.ne).elim fun k floor =>
      ⟨k - 1, by by_picture [floor, (T.ccw_zpow_loop_iff edge.ne.symm).2 (sub_one_lt k)]⟩
  obtain ⟨F', leads', past⟩ := leads.rung.exists_past ((T.loop F.2 ^ j) s)
  rw [← zpow_apply_mem (loops F.2) j] at hs
  have right : F'.2 ≠ F.2 := by
    by_picture [ahead, ne_of_mem_of_not_mem leads'.rung.mem hs, past, leads'.rung.farey.ne,
      mt (leads'.left.inter_nonempty (B := Aᶜ) (.single ⟨turned edge j, leads.rung.notMem, hs⟩) leads.rung.notMem)
        fun ⟨_, h, h'⟩ => h' h]
  exact ⟨F', leads.trans leads', by by_picture [leads.beyond, left, leads'.beyond, right]⟩

/-- The track closes up. -/
theorem IsRung.exists_accompanies (h : IsRung A E)
    (finite : ∀ p q, {B | (∃ γ ∈ T.deck, ⇑γ ⁻¹' A = B) ∧ p ∈ B ∧ q ∉ B}.Finite) :
    ∃ δ ∈ T.deck, (∀ x, δ x ≠ x) ∧ Accompanies A δ ∧ Accompanies Aᶜ δ := by
  choose next leads ahead using fun E : {E // IsRung A E} => E.2.exists_ahead loops
  obtain ⟨R, succ⟩ : ∃ R : ℕ → {E // IsRung A E}, ∀ n, (R (n + 1)).1 = next (R n) :=
    ⟨Nat.rec ⟨E, h⟩ fun _ F => ⟨next F, (leads F).rung⟩, fun _ => rfl⟩
  have later {i j : ℕ} (lt : i < j) :
      Leads A (R i).1 (R j).1 ∧ Ccw (R i).1.2 (R j).1.2 (R j).1.1 ∧ Ccw (R i).1.2 (R j).1.1 (R i).1.1 := by
    induction j, lt using Nat.le_induction with
    | base => exact succ i ▸ ⟨leads _, ahead _⟩
    | succ j _ ih => rw [succ]; exact ⟨ih.1.trans (leads _), by by_picture [ih.2, ahead (R j)]⟩
  -- Move each rung to the standard lift of its edge. Two of them then show the same colouring.
  choose γ hγ fst snd using fun n => (T.over_liftEdge _).exists_deck (T.over_under (R n).2.farey)
  obtain ⟨i, j, lt, edge, colours⟩ : ∃ i j, i < j ∧ T.under (R i).1.1 (R i).1.2 = T.under (R j).1.1 (R j).1.2 ∧
      ⇑(γ i) ⁻¹' A = ⇑(γ j) ⁻¹' A := by
    have few := (Set.finite_univ (α := Fin T.size)).prod
      (Set.finite_iUnion fun e => finite (T.liftEdge e).1 (T.liftEdge e).2)
    have repeats := few.exists_lt_map_eq_of_forall_mem (f := fun n => (T.under (R n).1.1 (R n).1.2, ⇑(γ n) ⁻¹' A))
      fun n => by exact ⟨trivial, Set.mem_iUnion.2
        ⟨T.under (R n).1.1 (R n).1.2, ⟨_, hγ n, rfl⟩, by simp [fst, snd, (R n).2.mem, (R n).2.notMem]⟩⟩
    simpa using repeats
  obtain ⟨δ, hδ, invariant, left, right⟩ :
      ∃ δ ∈ T.deck, (∀ x, δ x ∈ A ↔ x ∈ A) ∧ δ (R i).1.1 = (R j).1.1 ∧ δ (R i).1.2 = (R j).1.2 :=
    ⟨γ j * (γ i)⁻¹, mul_mem (hγ j) (inv_mem (hγ i)), fun x => by simpa using (Set.ext_iff.1 colours ((γ i)⁻¹ x)).symm,
      by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 (fst i).symm, edge, fst],
      by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 (snd i).symm, edge, snd]⟩
  have ladder : IsLadderEdge δ _ _ := ⟨deck_le_modular hδ, (R i).2.farey, left ▸ right ▸ (later lt).2⟩
  refine ⟨δ, hδ, fun x fixed => ?_, ⟨invariant, _, (R i).2.mem, left ▸ (later lt).1.left⟩,
    fun x => not_congr (invariant x), _, (R i).2.notMem, right ▸ (later lt).1.right⟩
  obtain ⟨k, before, after⟩ := ladder.exists_between x
  exact after (fixed ▸ ladder.order before)

/-- A colouring with nested translates is invariant under a power of a curve. -/
theorem IsRung.exists_isCurve (h : IsRung A E) (nested : ∀ γ ∈ T.deck, AreNested A (⇑γ ⁻¹' A))
    (finite : ∀ p q, {B | (∃ γ ∈ T.deck, ⇑γ ⁻¹' A = B) ∧ p ∈ B ∧ q ∉ B}.Finite) :
    ∃ τ, T.IsCurve τ ∧ ∃ n : ℕ, 0 < n ∧ ∀ x, (τ ^ n) x ∈ A ↔ x ∈ A := by
  obtain ⟨δ, hδ, moves, inside, outside⟩ := h.exists_accompanies loops finite
  have hyperbolic := T.isHyperbolic hδ moves
  obtain ⟨τ, curve, n, pos, rfl⟩ := T.exists_isCurve_pow hδ hyperbolic fun γ hγ crosses => by
    have meet {V W : Set Cusp} (hV : Accompanies V δ) (hW : Accompanies W δ) :=
      hV.inter_nonempty (hW.conj (deck_le_modular hγ)) hyperbolic (mul_mem (mul_mem hγ hδ) (inv_mem hγ)) crosses
    exact nested _ (inv_mem hγ) (meet inside inside) (meet inside outside) (meet outside inside) (meet outside outside)
  exact ⟨τ, curve, n, pos, inside.invariant⟩

end

end Systole

end MappingClasses
