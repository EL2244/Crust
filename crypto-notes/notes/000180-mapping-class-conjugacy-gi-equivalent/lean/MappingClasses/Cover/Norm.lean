import MappingClasses.Cover.Weight
import MappingClasses.Cover.Lifts

/-!
# The norm of a class

A chord runs through a strip of triangles. An edge that crosses the image of the chord crosses or is the image of a side
of one of these triangles. So a class multiplies weights by at most about its norm, and the norm is submultiplicative.
Section 6.2 quotes these facts from Lemma 8.3 of note 000179 on braids. We keep track only of the number of bits of the
norm. Two further bounds for the weights of arcs close the file.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {φ ψ γ : Perm Cusp} {H K : ℕ}

open Triangulation

namespace NormBits

theorem mono (h : NormBits φ H) (le : H ≤ K) : NormBits φ K := fun x y e =>
  have le := Nat.pow_le_pow_right two_pos le
  ⟨(h x y e).1.trans_le le, (h x y e).2.trans_le le⟩

theorem inv (h : NormBits φ H) : NormBits φ⁻¹ H := fun x y e => by simpa only [inv_inv] using (h x y e).symm

theorem of_mem (h : γ ∈ modular) (H : ℕ) : NormBits γ H := fun x y e => by
  simp only [modular.weight_apply h, modular.weight_apply (inv_mem h), weight_eq_zero_iff.2 (.inr e), Nat.two_pow_pos,
    and_self]

theorem modular_mul (h : NormBits φ H) (hγ : γ ∈ modular) : NormBits (γ * φ) H := fun x y e =>
  ⟨(modular.weight_apply hγ ..).trans_lt (h x y e).1, (h _ _ (e.map (inv_mem hγ))).2⟩

/-- A class multiplies weights by at most about its norm. -/
theorem weight_lt (h : NormBits φ H) (order : PreservesOrder φ) (a b : Cusp) :
    weight (φ a) (φ b) < (weight a b + 1) * 2 ^ (H + 2) := by
  let C (x y : Cusp) := edgesCrossed (φ x) (φ y)
  have fin (x y : Cusp) : (C x y).Finite := finite_edgesCrossed _ _
  have small {x y : Cusp} (e : Farey x y) : (C x y).ncard < 2 ^ H := weight_eq_ncard .. ▸ (h x y e).1
  have four := Nat.pow_add 2 H 2
  -- Each triangle adds few edges to those that separate `a` from the cusps met so far.
  have step {x y z : Cusp} (t : FareyTriangle x y z) (right : Ccw y x a) {s : Set (Cusp × Cusp)}
      (sub : s ⊆ C a x ∪ C a y ∪ C a z) : s.ncard ≤ (C a x ∪ C a y).ncard + 2 ^ (H + 2) := by
    have sub' : s ⊆ C a x ∪ C a y ∪ insert (φ x, φ y) (C x z ∪ C y z) := fun G mem =>
        (sub mem).elim .inl fun ⟨e, ha, hz⟩ => by
      obtain k | k | k | k | k : Ccw G.1 G.2 (φ x) ∨ Ccw G.1 G.2 (φ y) ∨ (G.1 = φ x ∧ G.2 = φ y) ∨ Ccw G.2 G.1 (φ x) ∨
          Ccw G.2 G.1 (φ y) := by by_picture [order t.ccw, order right, ha, hz]
      exacts [.inl (.inl ⟨e, ha, k⟩), .inl (.inr ⟨e, ha, k⟩), .inr (.inl (Prod.ext k.1 k.2)),
        .inr (.inr (.inl ⟨e, k, hz⟩)), .inr (.inr (.inr ⟨e, k, hz⟩))]
    have := (Set.ncard_le_ncard sub' (((fin a x).union (fin a y)).union (((fin x z).union (fin y z)).insert _))).trans
      (Set.ncard_union_le _ _)
    have := Set.ncard_insert_le (φ x, φ y) (C x z ∪ C y z)
    have := Set.ncard_union_le (C x z) (C y z)
    have := small t.2.1
    have := small t.2.2.1.symm
    omega
  have walk (w : List Bool) {E : Cusp × Cusp} (e : Farey E.1 E.2) (right : Ccw E.2 E.1 a) :
      (C a (walkApex E w)).ncard ≤ (C a E.1 ∪ C a E.2).ncard + (w.length + 1) * 2 ^ (H + 2) := by
    induction w generalizing E with
    | nil => simpa [walkApex_nil] using step e.triangle right Set.subset_union_right
    | cons t w ih =>
      have := ih (farey_turnEdge e t) (by cases t <;> dsimp only [turnEdge] <;> by_picture [e.triangle.ccw, right])
      have := step e.triangle right (s := C a (turnEdge E t).1 ∪ C a (turnEdge E t).2) (by
        cases t
        exacts [fun _ k => k.elim .inr (.inl ∘ .inr), fun _ k => k.elim (.inl ∘ .inl) .inr])
      rw [walkApex_cons, List.length_cons, Nat.succ_mul]
      omega
  obtain (rfl | e) | ⟨E, w, t, rfl⟩ := chord_cases a b
  · rw [weight_eq_zero_iff.2 (.inl rfl)]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · have := (h a b e).1
    rw [Nat.succ_mul]
    omega
  · have := walk w t.1.symm t.ccw
    have := Set.ncard_union_le (C a E.1) (C a E.2)
    have := small t.2.1.symm
    have := small t.2.2.1
    rw [weight_walkApex t, weight_eq_ncard, Nat.succ_mul]
    change (C a _).ncard < _
    omega

/-- The norm is submultiplicative. -/
theorem mul (h : NormBits φ H) (h' : NormBits ψ K) (hφ : PreservesOrder φ) (hψ : PreservesOrder ψ) :
    NormBits (φ * ψ) (H + K + 2) := fun x y e =>
  ⟨(h.weight_lt hφ _ _).trans_le ((Nat.mul_le_mul_right _ (h' x y e).1).trans_eq (by ring)),
    (h'.inv.weight_lt hψ.inv _ _).trans_le ((Nat.mul_le_mul_right _ (h x y e).2).trans_eq (by ring))⟩

theorem pow (h : NormBits φ H) (order : PreservesOrder φ) (n : ℕ) : NormBits (φ ^ n) (n * (H + 2)) := by
  induction n with
  | zero => exact pow_zero φ ▸ of_mem (one_mem _) _
  | succ n ih => exact pow_succ φ n ▸ (ih.mul h (order.pow n) order).mono (le_of_eq (by ring))

end NormBits

theorem IsLift.weight_eq_of_over (h : IsLift T T' φ) {x y u v : Cusp} {e : Fin T.size} (k : T.Over x y e)
    (k' : T.Over u v e) : weight (φ u) (φ v) = weight (φ x) (φ y) := by
  obtain ⟨γ, mem, rfl, rfl⟩ := k.exists_deck k'
  simpa using modular.weight_apply (deck_le_modular (h.conj_mem mem)) (φ x) (φ y)

/-- The norm can be read off one lift of each edge. -/
theorem IsLift.normBits (h : IsLift T T' φ) (fwd : ∀ e, ∃ x y, T.Over x y e ∧ weight (φ x) (φ y) < 2 ^ H)
    (bwd : ∀ e, ∃ x y, T'.Over x y e ∧ weight (φ⁻¹ x) (φ⁻¹ y) < 2 ^ H) : NormBits φ H := fun u v e =>
  let ⟨_, _, k, lt⟩ := fwd (T.under u v)
  let ⟨_, _, k', lt'⟩ := bwd (T'.under u v)
  ⟨(h.weight_eq_of_over k (T.over_under e)).trans_lt lt, (h.inv.weight_eq_of_over k' (T'.over_under e)).trans_lt lt'⟩

/-- A surface has only finitely many arcs of bounded weight. -/
theorem Triangulation.exists_finite_weight_le (T : Triangulation) (N : ℕ) : ∃ s : Set (Cusp × Cusp), s.Finite ∧
    ∀ a b, a ≠ b → weight a b ≤ N → ∃ γ ∈ T.deck, (γ a, γ b) ∈ s := by
  refine ⟨_, Set.finite_iUnion fun e => ((T.over_liftEdge e).farey.finite_linked_weight_le N).insert (T.liftEdge e),
    fun a b ne le => ?_⟩
  obtain ⟨x, y, e, meets⟩ : ∃ x y, Farey x y ∧ (a = x ∧ b = y ∨ Linked a b x y) := by
    by_contra none
    exact none ⟨a, b, farey_of_forall_not_linked ne fun x y e l => none ⟨x, y, e, .inr l⟩, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨γ, mem, hx, hy⟩ := (T.over_under e).exists_deck (T.over_liftEdge _)
  refine ⟨γ, mem, Set.mem_iUnion.2 ⟨T.under x y, meets.imp ?_ fun l => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact Prod.ext hx hy
  · exact hx ▸ hy ▸ (preservesOrder_of_mem mem).linked l
  · exact (modular.weight_apply (deck_le_modular mem) a b).trans_le le

/-- A triangle inequality, for a path that turns about the cusp `y` by at most one full turn. -/
theorem Triangulation.weight_le_add (T : Triangulation) {x y z : Cusp} (h : Ccw x y z) (turn : ¬ Ccw y (T.loop y z) x) :
    weight x z ≤ weight x y + weight y z + T.size := by
  -- The edges that cross `xz` but neither of the other two sides end at `y`, and lie over different edges of `T`.
  let fan := {G ∈ edgesCrossed x z | G.2 = y}
  have inj : Set.InjOn (fun G : Cusp × Cusp => T.under G.1 G.2) fan := by
    rintro ⟨u, y⟩ ⟨hu, rfl⟩ ⟨v, _⟩ ⟨hv, ⟨⟩⟩ (eq : T.under u y = T.under v y)
    obtain ⟨γ, mem, rfl, fixed⟩ := (T.over_under hu.1).exists_deck (eq ▸ T.over_under hv.1)
    obtain ⟨k, rfl⟩ := exists_eq_zpow_loop mem fixed
    have bound {u : Cusp} {k : ℤ} (hu : Ccw u y z) (hv : Ccw y ((T.loop y ^ k) u) x) : k < 1 := by
      have next := preservesOrder_of_mem (T.loop_mem y) hu
      rw [loop_apply_self] at next
      rw [← T.ccw_zpow_loop_iff hu.ne₁₂, zpow_one]
      by_picture [next, turn, hv]
    have := bound hu.2.2 hv.2.1
    have := bound (k := -k) hv.2.2 (by simpa using hu.2.1)
    simp [show k = 0 by omega]
  have few : fan.ncard ≤ T.size := by simpa using Set.ncard_le_ncard_of_injOn (t := Set.univ) _ (fun _ _ => trivial) inj
  have sub : edgesCrossed x z ⊆ edgesCrossed x y ∪ edgesCrossed y z ∪ fan := fun G mem => by
    obtain k | k | k : Ccw G.1 G.2 y ∨ Ccw G.2 G.1 y ∨ G.2 = y := by by_picture [h, mem.2]
    exacts [.inl (.inl ⟨mem.1, mem.2.1, k⟩), .inl (.inr ⟨mem.1, k, mem.2.2⟩), .inr ⟨mem, k⟩]
  have := (Set.ncard_le_ncard sub (((finite_edgesCrossed x y).union (finite_edgesCrossed y z)).union
    ((finite_edgesCrossed x z).subset fun _ => And.left))).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (edgesCrossed x y) (edgesCrossed y z)
  simp only [weight_eq_ncard]
  omega

end MappingClasses
