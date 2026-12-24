import MappingClasses.Compute.Sequences

/-!
# Medians, and turning about a cusp

The *median* of three cusps is the Farey triangle at which the paths between them meet. We find it by binary search. A
second binary search counts the whole turns about a cusp `p` that lead from one cusp to another, where a whole turn is
the peripheral loop `T.loop p`. We also compute this loop from `p`, and `p` from the loop.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- One can find the triangle whose corners separate three cusps. Walk from the edge at which the chord `ab` begins to
the edge at which the chord `bc` begins, and see where `c` is left behind. -/
theorem canFind_median : CanFind (fun ((a, b, c) : Cusp × Cusp × Cusp) => Ccw a b c)
    fun (a, b, c) ((x, y, z) : Cusp × Cusp × Cusp) =>
      FareyTriangle x y z ∧ (a = x ∨ Ccw x a y) ∧ (b = y ∨ Ccw y b z) ∧ (c = z ∨ Ccw z c x) := by
  have path : CanFind (fun ((a, b, c) : Cusp × Cusp × Cusp) => Ccw a b c) fun (a, b, c) ((E, w) : Chord × Word Bool) =>
      Farey E.1 E.2 ∧ E.1 = a ∧ (b = E.2 ∨ Ccw a E.2 b) ∧ (walkEdge E w.toList).2 = b ∧
        ¬ Ccw b c (walkEdge E w.toList).1 := by
    refine ⟨fun (a, b, c) => ((a, cornerOf a b), turnWord (a, cornerOf a b) (apex (cornerOf b c) b)), by polytime, ?_⟩
    rintro ⟨a, b, c⟩ (h : Ccw a b c)
    have before {a b : Cusp} (ne : a ≠ b) : b = cornerOf a b ∨ Ccw a (cornerOf a b) b := by
      by_picture [(cornerOf_spec ne).1.triangle.ccw, (cornerOf_spec ne).2]
    dsimp only
    rw [walkEdge_turnWord (F := (cornerOf b c, b)) (cornerOf_spec h.ne₁₂).1 (cornerOf_spec h.ne₂₃).1.symm
      (by dsimp only; by_picture [h, before h.ne₁₂, before h.ne₂₃])]
    exact ⟨(cornerOf_spec h.ne₁₂).1, rfl, before h.ne₁₂, rfl, by dsimp only; by_picture [before h.ne₂₃]⟩
  refine path.bind ⟨fun ((_, _, c), E, w) =>
    let F := walkWord E (w.take (bisect (fun k => c = (walkWord E (w.take k)).2 ∨
      Ccw (walkWord E (w.take k)).2 c (walkWord E (w.take k)).1) w.length))
    (F.1, F.2, apex F.1 F.2), by polytime, ?_⟩
  rintro ⟨⟨a, b, c⟩, E, ⟨w⟩⟩ ⟨h, edge, rfl, first, rfl, last⟩
  dsimp only at h
  simp only [walkWord_eq edge, Word.toList_take, Word.length]
  obtain ⟨lt, ahead, behind⟩ := bisect_spec (N := w.length)
    (p := fun k => c = (walkEdge E (w.take k)).2 ∨ Ccw (walkEdge E (w.take k)).2 c (walkEdge E (w.take k)).1)
    (by simp only [List.take_zero, walkEdge_nil]; by_picture [h, first])
    (by simp only [List.take_length]; by_picture [h, last])
  generalize bisect _ _ = k at lt ahead behind ⊢
  have t := (farey_walkEdge edge (w.take k)).triangle
  have start := beyond_walkEdge edge (w.take k)
  have finish := beyond_walkEdge (farey_walkEdge edge (w.take (k + 1))) (w.drop (k + 1))
  rw [← walkEdge_append, List.take_append_drop] at finish
  rw [List.take_succ_eq_append_getElem lt, walkEdge_append] at finish behind
  generalize walkEdge E (w.take k) = F at *
  have ha : E.1 = F.1 ∨ Ccw F.1 E.1 F.2 := by by_picture [edge.ne, t.farey.ne, start]
  refine ⟨t, ha, ?_⟩
  generalize w[k] = turn at finish behind
  cases turn <;> simp only [walkEdge_cons, walkEdge_nil, turnEdge] at finish behind
  · exact ⟨by by_picture [t.ccw.ne₂₃, finish], by by_picture [t.ccw, ahead, behind]⟩
  · have hb : (walkEdge E w).2 = apex F.1 F.2 ∨ Ccw (apex F.1 F.2) (walkEdge E w).2 F.1 := by
      by_picture [t.ccw.ne₁₃, finish]
    by_picture [t.ccw, ahead, behind, hb, ha, h]

variable {T : Triangulation} {p x y : Cusp}

/-- Every whole turn about `p` takes the chord `xy` across another edge at `p`. -/
private theorem ccw_zpow_loop_weight (T : Triangulation) (hx : x ≠ p) (hy : y ≠ p) :
    Ccw p y ((T.loop p ^ (weight x y + 2 : ℤ)) x) := by
  by_contra far
  have mem (k : ℤ) := zpow_mem (T.loop_mem p) k
  have turn (k : ℤ) {u v : Cusp} : Ccw p ((T.loop p ^ k) u) ((T.loop p ^ k) v) ↔ Ccw p u v := by
    simpa using T.ccw_apply_iff (mem k) (x := p) (y := u) (z := v)
  have edges (k : ℤ) {u : Cusp} (h : Farey p u) : Farey p ((T.loop p ^ k) u) := by
    simpa using h.map (T.deck_le_modular (mem k))
  obtain ⟨u, edge, before, after⟩ : ∃ u, Farey p u ∧ ¬ Ccw p x u ∧ Ccw p x ((T.loop p ^ (1 : ℤ)) u) := by
    obtain ⟨u, edge⟩ := exists_farey p
    obtain ⟨k, h₁, h₂⟩ := T.exists_floor_loop edge.ne.symm hx
    exact ⟨_, edges k edge, h₁, by rwa [add_comm, zpow_add] at h₂⟩
  have order {i j : ℤ} := T.ccw_zpow_loop_iff (i := i) (j := j) edge.ne.symm
  have := Set.ncard_le_ncard_of_injOn (s := (Finset.range (weight x y + 1) : Set ℕ)) (t := edgesCrossed x y)
    (fun i => (p, (T.loop p ^ (i + 1 : ℤ)) u)) (fun i hi => ?_) (fun i _ j _ eq => ?_) (finite_edgesCrossed x y)
  · simp only [Set.ncard_coe_finset, Finset.card_range, ← weight_eq_ncard] at this
    omega
  · have lt : i < weight x y + 1 := by simpa using hi
    have h₁ := mt (order (i := i + 1) (j := 1)).1 (by omega)
    have h₂ := (order (i := i + 1) (j := weight x y + 2)).2 (by omega)
    refine ⟨edges _ edge, ?_, ?_⟩ <;> dsimp only
    · by_picture [after, h₁, h₂.ne₁₂]
    · have ne : (T.loop p ^ (weight x y + 2 : ℤ)) x ≠ p := fun eq =>
        hx ((T.loop p ^ _).injective (eq.trans (T.zpow_loop_apply_self p _).symm))
      by_picture [h₂, mt (turn (weight x y + 2)).1 before, ne, far, hy]
  · have h₁ := order (i := i + 1) (j := j + 1)
    have h₂ := order (i := j + 1) (j := i + 1)
    simp only [(Prod.mk.inj eq).2, not_ccw_self_right, false_iff] at h₁ h₂
    omega

open Compressed

/-- The loop at a cusp is the first power of a left turn that is a deck transformation. -/
@[ptime] protected theorem Compressed.Spelled.loop {A : Type} {e : A → Tree} {T : A → Triangulation} {x : A → Cusp}
    (hT : PTime e T) (hx : PTime e x) : Spelled e fun a => (T a).loop (x a) := by
  obtain ⟨γ, hγ, top⟩ := exists_spelled hx
  have edge (a : A) : Farey (x a) (γ a 0) := top a ▸ farey_base.map (hγ.mem a)
  choose n pos le loop distinct using fun a => (T a).exists_loop_eq_walk (edge a)
  have left (a : A) (k : ℕ) : (γ a * (N * N * S) ^ (k : ℤ)) ⊤ = x a ∧
      (γ a * (N * N * S) ^ (k : ℤ)) 0 = (apex (x a))^[k] (γ a 0) := by
    rw [zpow_natCast]
    induction k with
    | zero => simp [top]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih.2, ← ih.1,
        apex_edgeOf (mul_mem (hγ.mem a) (pow_mem (mul_mem (mul_mem N_mem N_mem) S_mem) k))]
      simp [pow_succ]
  have hn : PTime e n := by
    refine .of_pdec_le (.congr (p := fun q => ∃ k : ℕ, k < q.2 + 1 ∧ 0 < k ∧
      (T q.1).under (x q.1) ((γ q.1 * (N * N * S) ^ (k : ℤ)) 0) = (T q.1).under (x q.1) (γ q.1 0))
      (by polytime [Spelled.apply]) ?_) (PBound.of_le (by polytime) le)
    rintro ⟨a, m⟩
    simp only [left]
    refine ⟨fun h => ⟨n a, by omega, pos a, ?_⟩, fun ⟨k, lt, pos', eq⟩ => by_contra fun h => ?_⟩
    · simpa [← loop] using (T a).under_apply ((T a).loop_mem (x a)) (x a) (γ a 0)
    · exact pos'.ne' (distinct a k (by omega) 0 (pos a) eq)
  refine .congr (γ := fun a => carry (x a, γ a 0) (x a, (γ a * (N * N * S) ^ (n a : ℤ)) 0))
    (by polytime [Spelled.apply]) fun a => .symm ?_
  exact carry_eq ((T a).deck_le_modular ((T a).loop_mem _)) (edge a).ne ((T a).loop_apply_self _)
    ((loop a).trans (left a _).2.symm)

/-- One can count the whole turns about `p` that lead from `x` to `y`. -/
theorem canFind_wholeTurns : CanFind (fun ((_, p, x, y) : Triangulation × Cusp × Cusp × Cusp) => x ≠ p ∧ y ≠ p)
    fun (T, p, x, y) (k : Binary ℤ) => ¬ Ccw p y ((T.loop p ^ k.val) x) ∧ Ccw p y ((T.loop p ^ (k.val + 1)) x) := by
  refine ⟨fun (T, p, x, y) => ⟨bisect (fun k => ¬ Ccw p y ((T.loop p ^ (k - (weight y x + 2) : ℤ)) x))
    (weight y x + weight x y + 4) - (weight y x + 2 : ℤ)⟩, by polytime [Spelled.apply], ?_⟩
  rintro ⟨T, p, x, y⟩ ⟨hx, hy⟩
  obtain ⟨-, h₁, h₂⟩ := bisect_spec (p := fun k => ¬ Ccw p y ((T.loop p ^ (k - (weight y x + 2) : ℤ)) x))
    (N := weight y x + weight x y + 4)
    (by
      have := T.preservesOrder_of_mem (zpow_mem (T.loop_mem p) (-(weight y x + 2))) (ccw_zpow_loop_weight T hy hx)
      rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, T.zpow_loop_apply_self] at this
      simpa using this.asymm)
    (by
      rw [not_not, show ((weight y x + weight x y + 4 : ℕ) - (weight y x + 2) : ℤ) = weight x y + 2 by omega]
      exact ccw_zpow_loop_weight T hx hy)
  exact ⟨h₁, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_right_comm, not_not] using h₂⟩

/-- If three cusps follow each other at intervals of two whole turns about `p`, then edges at `p` separate them. So `p`
is a corner of their median. -/
private theorem median_has_corner {t : Cusp × Cusp × Cusp} (ne : y ≠ p)
    (eq : canFind_median.run ((T.loop p ^ (0 : ℤ)) y, (T.loop p ^ (2 : ℤ)) y, (T.loop p ^ (4 : ℤ)) y) = t) :
    t.1 = p ∨ t.2.1 = p ∨ t.2.2 = p := by
  have between (i : ℤ) : ∃ u, Farey p u ∧ Ccw p ((T.loop p ^ i) y) u ∧ Ccw p u ((T.loop p ^ (i + 2)) y) := by
    obtain ⟨u, edge⟩ := exists_farey p
    obtain ⟨k, h₁, h₂⟩ := T.exists_floor_loop ne edge.ne.symm
    have mem := zpow_mem (T.loop_mem p) (i + 1 - k)
    have h₀ : Ccw p ((T.loop p ^ (k - 1)) y) u := by
      by_picture [(T.ccw_zpow_loop_iff ne).2 (show k - 1 < k by omega), h₁, edge.ne]
    rw [← T.ccw_apply_iff mem, ← Perm.mul_apply, ← zpow_add, T.zpow_loop_apply_self] at h₀ h₂
    rw [show i + 1 - k + (k - 1) = i by omega] at h₀
    rw [show i + 1 - k + (k + 1) = i + 2 by omega] at h₂
    exact ⟨_, by simpa only [T.zpow_loop_apply_self] using edge.map (T.deck_le_modular mem), h₀, h₂⟩
  obtain ⟨u, pu, h₁, h₂⟩ := between 0
  obtain ⟨v, pv, h₃, h₄⟩ := between 2
  simp only [Int.reduceAdd] at h₂ h₄
  generalize (T.loop p ^ (0 : ℤ)) y = a, (T.loop p ^ (2 : ℤ)) y = b, (T.loop p ^ (4 : ℤ)) y = c at h₁ h₂ h₃ h₄ eq
  have median := canFind_median.spec (a, b, c) (show Ccw a b c by by_picture [h₁, h₂, h₃, h₄])
  rw [eq] at median
  obtain ⟨x, y, z⟩ := t
  obtain ⟨t, ha, hb, hc⟩ := median
  dsimp only
  have : ¬ Ccw x p y := by by_picture [t.ccw, hb, hc, h₃, h₄, pv.not_linked t.farey]
  have : ¬ Ccw z p x := by by_picture [t.ccw, ha, hb, h₁, h₂, pu.not_linked t.rotate.rotate.farey]
  by_picture [t.ccw, ‹¬ Ccw x p y›, this, ha, hb, h₁.trans h₂, hc, h₃.trans h₄]

/-- One can find a cusp from the loop around it, by trying the three corners of such a median. -/
theorem Compressed.ptime_of_spelled_loop {A : Type} {e : A → Tree} {T : A → Triangulation} {p : A → Cusp}
    (h : Spelled e fun a => (T a).loop (p a)) : PTime e p := by
  have fixed (a : A) (x : Cusp) : (T a).loop (p a) x = x ↔ x = p a := by
    simpa using (T a).zpow_loop_apply_eq_iff (p := p a) (i := 1) (x := x)
  obtain ⟨γ, hγ, eq⟩ : ∃ γ, Spelled e γ ∧ ∀ a, γ a = (T a).loop (p a) := ⟨_, h, fun _ => rfl⟩
  obtain ⟨y, hy, ne⟩ : ∃ y : A → Cusp, PTime e y ∧ ∀ a, y a ≠ p a :=
    ⟨fun a => if γ a ⊤ = ⊤ then 0 else ⊤, by polytime [Spelled.apply], fun a => by have := farey_base.ne; grind⟩
  obtain ⟨t, ht, corner⟩ : ∃ t : A → Cusp × Cusp × Cusp, PTime e t ∧
      ∀ a, (t a).1 = p a ∨ (t a).2.1 = p a ∨ (t a).2.2 = p a := by
    refine ⟨fun a => canFind_median.run ((γ a ^ (0 : ℤ)) (y a), (γ a ^ (2 : ℤ)) (y a), (γ a ^ (4 : ℤ)) (y a)),
      by polytime [Spelled.apply], fun a => ?_⟩
    simp only [eq]
    exact median_has_corner (ne a) rfl
  refine .congr (f := fun a => if γ a (t a).1 = (t a).1 then (t a).1 else if γ a (t a).2.1 = (t a).2.1 then (t a).2.1
    else (t a).2.2) (by polytime [Spelled.apply]) fun a => ?_
  simp only [eq, fixed]
  have := corner a
  grind

end MappingClasses
