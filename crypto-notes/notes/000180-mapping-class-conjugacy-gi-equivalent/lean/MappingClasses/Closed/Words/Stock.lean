import MappingClasses.Closed.Words.Routes
import MappingClasses.Words.Size

/-!
# A stock of short descriptions

To bound the size of a normal form we have to show that some short straight-line program describes it. This file does
the bookkeeping, and no algorithm uses it.

A *walk* between two edges is a word in the two moves that reverse an edge (`true`) and pass to the next side of its
triangle (`false`). We keep a *stock* of such words. An *operation* adds the product of two of their parts, or a power
of a short word. The joint cost of the stock grows quadratically with the number of operations, and the lengths of its
words grow exponentially. Any part of a walk is free, and a walk has to pass every edge that lies between its ends.
-/

noncomputable section

namespace MappingClasses

open Complexity Compressed Equiv

/-- The edge to which a word leads. -/
def walkTo (X : Chord) (u : List Bool) : Chord := edgeOf (ofEdge X.1 X.2 * spell u)

variable {E X Y Z : Chord} {u v : List Bool} {γ : Perm Cusp}

theorem farey_walkTo (X : Chord) (u : List Bool) : Farey (walkTo X u).1 (walkTo X u).2 :=
  farey_base.map (mul_mem (ofEdge_mem _ _) (spell_mem u))

theorem walkTo_nil (h : Farey X.1 X.2) : walkTo X [] = X := by simp [walkTo, edgeOf, h.ofEdge_top, h.ofEdge_zero]

theorem walkTo_append (X : Chord) (u v : List Bool) : walkTo X (u ++ v) = walkTo (walkTo X u) v := by
  simp only [walkTo, modular.ofEdge_eq (mul_mem (ofEdge_mem _ _) (spell_mem u)), spell_append, mul_assoc]

theorem walkTo_true (h : Farey X.1 X.2) : walkTo X [true] = X.swap := by
  simp [walkTo, edgeOf, spell_cons, generator, S_top, S_zero, h.ofEdge_top, h.ofEdge_zero, Prod.swap]

theorem walkTo_false (h : Farey X.1 X.2) : walkTo X [false] = (X.2, apex X.1 X.2) := by
  simp [walkTo, edgeOf, spell_cons, generator, N_top, N_zero, ← apex_edgeOf (ofEdge_mem _ _), h.ofEdge_top,
    h.ofEdge_zero]

theorem walkTo_smul (h : Farey X.1 X.2) (hγ : γ ∈ modular) (u : List Bool) : walkTo (γ • X) u = γ • walkTo X u := by
  simp only [walkTo, edgeOf, smul_chord, modular.ofEdge_apply hγ h, Perm.mul_apply]

@[polytime] theorem polyTime_walkTo : PolyTime fun p : Chord × Word Bool => walkTo p.1 p.2.toList := by
  have : Spelled enc fun p : Chord × Word Bool => ofEdge p.1.1 p.1.2 * spell p.2.toList :=
    .mul (.ofEdge (by polytime) (by polytime)) (.word (by polytime))
  exact ((this.apply (.const ⊤)).pair (this.apply (.const 0))).polyTime

/-- One can find a walk between any two edges. -/
theorem canFind_walkTo : CanFind (fun ((X, Z) : Chord × Chord) => Farey X.1 X.2 ∧ Farey Z.1 Z.2)
    fun (X, Z) (w : Word Bool) => walkTo X w.toList = Z := by
  obtain ⟨w, fast, eq⟩ : Spelled enc fun p : Chord × Chord => (ofEdge p.1.1 p.1.2)⁻¹ * ofEdge p.2.1 p.2.2 :=
    (Spelled.ofEdge (by polytime) (by polytime)).inv.mul (.ofEdge (by polytime) (by polytime))
  exact ⟨w, fast.polyTime, fun (X, Z) ⟨_, h⟩ => by simp [walkTo, edgeOf, ← eq, h.ofEdge_top, h.ofEdge_zero]⟩

/-- The bounds on the joint cost and on the lengths of the words in `S` after `t` operations, starting from cost `B`. -/
structure Stock (B t : ℕ) (S : Set (List Bool)) : Prop where
  pos : 0 < B
  cheap : Cheap (B * (t + 1) * (t + 1)) S
  short : ∀ w ∈ S, w.length < 2 ^ (B * (t + 1))

namespace Stock

/-- Part of a word in `S` leads from `X` to `Y`. -/
def Spans (S : Set (List Bool)) (X Y : Chord) : Prop := ∃ w ∈ S, ∃ u, u <:+: w ∧ walkTo X u = Y

/-- In `j` more operations one can build a walk from `X` to `Y`. -/
def Builds (B : ℕ) (S : Set (List Bool)) (j : ℕ) (X Y : Chord) : Prop :=
  ∀ t S₁, Stock B t S₁ → S ⊆ S₁ → ∃ S₂, Stock B (t + j) S₂ ∧ S₁ ⊆ S₂ ∧ Spans S₂ X Y

/-- In `j` more operations one can build a walk between the two edges, in either direction. -/
structure Near (B : ℕ) (S : Set (List Bool)) (j : ℕ) (X Y : Chord) : Prop where
  left : Farey X.1 X.2
  right : Farey Y.1 Y.2
  forth : Builds B S j X Y
  back : Builds B S j Y X

variable {B t i j : ℕ} {S S' : Set (List Bool)}

theorem mono (h : Stock B i S) (le : i ≤ j) : Stock B j S :=
  ⟨h.pos, h.cheap.mono (by gcongr) .rfl,
    fun w hw => (h.short w hw).trans_le (Nat.pow_le_pow_right (by omega) (by gcongr))⟩

theorem add (h : Stock B t S) (cheap : Cheap (B * (t + 1) * (t + 1) + 1 + B * (t + 1)) (insert u S))
    (short : u.length < 2 ^ (B * (t + 1)) * 2 ^ B) : Stock B (t + 1) (insert u S) := by
  refine ⟨h.pos, cheap.mono ?_ .rfl, ?_⟩
  · have : 1 ≤ B * (t + 2) := Nat.mul_pos h.pos (by omega)
    linarith
  · rintro w (rfl | hw)
    exacts [by rwa [mul_add_one B, pow_add], (h.mono t.le_succ).short w hw]

theorem Spans.mono (h : Spans S X Y) (sub : S ⊆ S') : Spans S' X Y := h.imp fun _ => .imp_left (sub ·)

theorem Spans.smul (h : Spans S X Y) (hX : Farey X.1 X.2) (hγ : γ ∈ modular) : Spans S (γ • X) (γ • Y) :=
  let ⟨w, hw, u, part, eq⟩ := h
  ⟨w, hw, u, part, eq ▸ walkTo_smul hX hγ u⟩

private theorem exists_split (hE : Farey E.1 E.2) (hX : Farey X.1 X.2) (left : OnLeft E X)
    (right : ¬ OnLeft E (walkTo X u)) : ∃ p q, u = p ++ [true] ++ q ∧ walkTo X p = E := by
  induction u generalizing X with
  | nil => exact absurd left (walkTo_nil hX ▸ right)
  | cons g u ih =>
    by_cases next : OnLeft E (walkTo X [g])
    · obtain ⟨p, q, rfl, eq⟩ := ih (farey_walkTo X [g]) next (by rwa [← walkTo_append])
      exact ⟨g :: p, q, rfl, (walkTo_append X [g] p).trans eq⟩
    cases g
    · exact absurd ((hX.triangle.onLeft_next hE).1 left) (walkTo_false hX ▸ next)
    refine ⟨[], u, rfl, (walkTo_nil hX).trans (Prod.ext_iff.2 ?_)⟩
    simp only [walkTo_true hX, OnLeft, Prod.swap] at next
    by_picture [left, next, hE.not_linked hX]

/-- A walk can be cut at any edge between its ends. -/
theorem Spans.split (h : Spans S X Z) (hE : Farey E.1 E.2) (hX : Farey X.1 X.2) (apart : ¬ (OnLeft E X ↔ OnLeft E Z)) :
    Spans S X E ∧ Spans S E Z := by
  obtain ⟨w, hw, u, part, rfl⟩ := h
  obtain ⟨p, q, rfl, eq⟩ : ∃ p q, u = p ++ q ∧ walkTo X p = E := by
    by_cases left : OnLeft E X
    · obtain ⟨p, q, rfl, eq⟩ := exists_split hE hX left fun h => apart (iff_of_true left h)
      exact ⟨p, _, List.append_assoc .., eq⟩
    · obtain ⟨p, q, rfl, eq⟩ := exists_split (E := E.swap) hE.symm hX ((onLeft_swap hE.ne hX.ne).2 left)
        fun h => apart (iff_of_false left ((onLeft_swap hE.ne (farey_walkTo X u).ne).1 h))
      exact ⟨_, q, rfl, by rw [walkTo_append, eq, walkTo_true (X := E.swap) hE.symm]; rfl⟩
  exact ⟨⟨w, hw, p, (List.prefix_append p q).isInfix.trans part, eq⟩,
    w, hw, q, (List.suffix_append p q).isInfix.trans part, by rw [walkTo_append, eq]⟩

theorem Spans.builds (h : Spans S X Y) : Builds B S j X Y :=
  fun _ S₁ stock sub => ⟨S₁, stock.mono (Nat.le_add_right ..), .rfl, h.mono sub⟩

theorem Builds.imp (h : Builds B S i X Y) (le : i ≤ j) (imp : ∀ S, Spans S X Y → Spans S E Z) : Builds B S j E Z :=
  fun t S₁ stock sub => (h t S₁ stock sub).imp fun S₂ h => ⟨h.1.mono (by omega), h.2.1, imp S₂ h.2.2⟩

/-- Joining two walks takes one operation. -/
theorem Builds.trans (h : Builds B S i X Y) (h' : Builds B S j Y Z) : Builds B S (i + j + 1) X Z := by
  intro t S₁ stock sub
  obtain ⟨S₂, stock, sub₂, w, hw, u, part, rfl⟩ := h t S₁ stock sub
  obtain ⟨S₃, stock, sub₃, w', hw', v, part', rfl⟩ := h' _ S₂ stock (sub.trans sub₂)
  refine ⟨insert (u ++ v) S₃, (stock.add ?_ ?_).mono (by omega), fun _ h => .inr (sub₃ (sub₂ h)),
    _, .inl rfl, _, List.infix_rfl, walkTo_append ..⟩
  · have := stock.cheap.flatten [u, v]
      (List.forall_mem_cons.2 ⟨⟨w, sub₃ hw, part⟩, List.forall_mem_singleton.2 ⟨w', hw', part'⟩⟩)
    exact this.mono (by have := Nat.mul_pos stock.pos (t + i + j).add_one_pos; simp only [List.length]; omega) (by simp)
  · have := part.length_le.trans_lt (stock.short w (sub₃ hw))
    have := part'.length_le.trans_lt (stock.short w' hw')
    exact lt_of_lt_of_le (by rw [List.length_append]; omega) (Nat.mul_le_mul_left _ (Nat.le_self_pow stock.pos.ne' 2))

/-- A walk can be repeated as often as another walk is long. -/
theorem Builds.pow (h : Builds B S j X Y) {k : ℕ} (long : ∀ u, walkTo X u = Y → k ≤ u.length + 1) (hE : Farey E.1 E.2)
    (hγ : γ ∈ modular) (mem : v ∈ S) (short : v.length < 2 ^ B) (eq : walkTo E v = γ • E) :
    Builds B S (j + 1) E (γ ^ k • E) := by
  intro t S₁ stock sub
  obtain ⟨S₂, stock, sub₂, w, hw, u, part, walk⟩ := h t S₁ stock sub
  have le : k ≤ 2 ^ (B * (t + j + 1)) := (long u walk).trans (part.length_le.trans_lt (stock.short w hw))
  refine ⟨insert (List.replicate k v).flatten S₂,
    stock.add ((stock.cheap.pow (sub₂ (sub mem)) le).mono (by omega) .rfl) ?_,
    fun _ h => .inr (sub₂ h), _, .inl rfl, _, List.infix_rfl, ?_⟩
  · simpa using Nat.mul_lt_mul_of_le_of_lt le short (Nat.two_pow_pos _)
  · clear le long
    induction k with
    | zero => simpa only [pow_zero, one_smul] using! walkTo_nil hE
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, walkTo_append, eq, walkTo_smul hE hγ, ih, smul_smul, pow_succ']

namespace Near

theorem of_spans (hX : Farey X.1 X.2) (hY : Farey Y.1 Y.2) (h : Spans S X Y) (h' : Spans S Y X) : Near B S j X Y :=
  ⟨hX, hY, h.builds, h'.builds⟩

theorem symm (h : Near B S j X Y) : Near B S j Y X := ⟨h.right, h.left, h.back, h.forth⟩

theorem mono (h : Near B S i X Y) (le : i ≤ j := by omega) : Near B S j X Y :=
  ⟨h.left, h.right, h.forth.imp le fun _ => id, h.back.imp le fun _ => id⟩

theorem trans (h : Near B S i X Y) (h' : Near B S j Y Z) : Near B S (i + j + 1) X Z :=
  ⟨h.left, h'.right, h.forth.trans h'.forth, add_comm i j ▸ h'.back.trans h.back⟩

theorem smul (h : Near B S j X Y) (hγ : γ ∈ modular) : Near B S j (γ • X) (γ • Y) :=
  ⟨h.left.map hγ, h.right.map hγ, h.forth.imp le_rfl fun _ s => s.smul h.left hγ,
    h.back.imp le_rfl fun _ s => s.smul h.right hγ⟩

theorem between (h : Near B S j X Z) (hE : Farey E.1 E.2) (left : OnLeft E X) (right : ¬ OnLeft E Z) : Near B S j X E :=
  ⟨h.left, hE, h.forth.imp le_rfl fun _ s => (s.split hE h.left fun k => right (k.1 left)).1,
    h.back.imp le_rfl fun _ s => (s.split hE h.right fun k => right (k.2 left)).2⟩

theorem swap (mem : [true] ∈ S) (hX : Farey X.1 X.2) : Near B S 0 X X.swap :=
  of_spans hX hX.symm ⟨_, mem, _, List.infix_rfl, walkTo_true hX⟩
    ⟨_, mem, _, List.infix_rfl, walkTo_true (X := X.swap) hX.symm⟩

end Near

end Stock

end MappingClasses
