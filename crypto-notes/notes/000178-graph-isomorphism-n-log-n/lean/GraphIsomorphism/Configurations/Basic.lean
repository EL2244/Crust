import GraphIsomorphism.Configurations.Definitions

/-!
# Reasoning with coherence (Section 5.4)

Two tuples of the same color cannot be told apart by counting. In practice there are two moves: the same entries may be
dropped, repeated or permuted in both tuples (`sub`), and the two tuples may be extended by a point, with the choices
for the one in bijection with the choices for the other (`exists_perm`). Every claim that a set is definable is a few of
these moves.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset

/-- Proves bounds on the lengths of explicit tuples. -/
macro "lengths" : tactic => `(tactic| (
  (try simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, true_and, and_true]) <;>
    omega))

/-- Proves that the entries of one explicit tuple, or of a pair of them, occur in another. -/
macro "entries" : tactic => `(tactic| (
  intro _
  simp +contextual only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, or_imp, true_or, or_true, implies_true, and_self, false_imp_iff]))

variable {V W C : Type} {w : ℕ} {χ : List V → C} {u v x y : List V} {a b : V}

namespace IsCoherent

theorem mono (hχ : IsCoherent w χ) {w' : ℕ} (le : w' ≤ w) : IsCoherent w' χ where
  length_eq hu hv := hχ.length_eq (hu.trans le) (hv.trans le)
  eq_iff hu hv := hχ.eq_iff (hu.trans le) (hv.trans le)
  rearrange hu hv e z sub hz := hχ.rearrange (hu.trans le) (hv.trans le) e z sub (hz.trans le)
  ncard_eq hu hv := hχ.ncard_eq (hu.trans_le le) (hv.trans_le le)

/-- Corresponding entries of two tuples of the same color form tuples of the same color. -/
theorem sub (hχ : IsCoherent w χ) (e : χ u = χ v) (sub : x.zip y ⊆ u.zip v := by entries)
    (len : x.length = y.length ∧ x.length ≤ w ∧ u.length ≤ w ∧ v.length ≤ w := by lengths) : χ x = χ y := by
  have := hχ.rearrange len.2.2.1 len.2.2.2 e _ sub (by rw [List.length_zip]; omega)
  rwa [List.map_fst_zip len.1.le, List.map_snd_zip len.1.ge] at this

/-- The same for tuples that are given by two maps on one list of indices, each followed by a further tuple. -/
theorem sub_map (hχ : IsCoherent w χ) {ι : Type} {f g : ι → V} {s t : List ι} (e : χ (s.map f ++ u) = χ (s.map g ++ v))
    (sub : t ⊆ s) (len : u.length = v.length ∧ t.length + u.length ≤ w ∧ s.length + u.length ≤ w := by lengths) :
    χ (t.map f ++ u) = χ (t.map g ++ v) := by
  refine hχ.sub e ?_
  rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_map', List.zip_map']
  exact List.append_subset.2 ⟨List.subset_append_of_subset_left _ (List.map_subset _ sub), List.subset_append_right ..⟩

/-- Points that have the same color over a tuple have the same color over fewer points. -/
theorem forget (hχ : IsCoherent w χ) (e : χ (a :: u) = χ (b :: u)) (sub : v ⊆ u := by entries)
    (len : u.length < w ∧ v.length < w := by lengths) : χ (a :: v) = χ (b :: v) := by
  refine hχ.sub e ?_
  simp only [List.zip_eq_zipWith, List.zipWith_cons_cons, List.zipWith_self]
  exact List.cons_subset_cons _ (List.map_subset _ sub)

/-- The color of a point over a tuple tells whether it is one of the entries. -/
theorem mem_iff (hχ : IsCoherent w χ) (e : χ (a :: u) = χ (b :: v)) (len : u.length < w ∧ v.length < w := by lengths) :
    a ∈ u ↔ b ∈ v := by
  have imp {a b u v} (e : χ (a :: u) = χ (b :: v)) (hu : u.length < w) (hv : v.length < w) (h : a ∈ u) : b ∈ v := by
    have same : u.length = v.length := Nat.succ.inj (hχ.length_eq (u := a :: u) (v := b :: v) hu hv e)
    rw [← List.map_fst_zip same.le] at h
    obtain ⟨⟨a', b'⟩, hp, rfl⟩ := List.mem_map.1 h
    obtain rfl : b = b' :=
      (hχ.eq_iff (u := a' :: u) (v := b :: v) hu hv e (a', b) (by simp) (a', b') (by simp [hp])).1 rfl
    exact (List.of_mem_zip hp).2
  exact ⟨imp e len.1 len.2, imp e.symm len.2 len.1⟩

theorem nodup_iff (hχ : IsCoherent w χ) (e : χ u = χ v) (len : u.length ≤ w ∧ v.length = u.length) :
    u.Nodup ↔ v.Nodup := by
  induction u generalizing v with
  | nil => rw [List.eq_nil_of_length_eq_zero len.2]
  | cons a u ih =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one len.2
    simp only [List.length_cons] at len
    rw [List.nodup_cons, List.nodup_cons, hχ.mem_iff e, ih (v := v) (hχ.sub e) (by omega)]

/-- An entry of `u` has a color of its own over `u`. -/
theorem eq_of_mem (hχ : IsCoherent w χ) (e : χ (a :: u) = χ (b :: u)) (h : a ∈ u) (len : u.length < w := by lengths) :
    b = a := by
  have := List.length_pos_of_mem h
  have e' : χ [a, a] = χ [b, a] := hχ.forget e (by simpa)
  simpa using hχ.mem_iff e'

variable [Finite V]

/-- The extensions of two tuples of the same color by one point can be matched color by color. -/
theorem exists_perm (hχ : IsCoherent w χ) (e : χ u = χ v) (len : u.length < w ∧ v.length < w := by lengths) :
    ∃ σ : Perm V, ∀ a, χ (a :: u) = χ (σ a :: v) := by
  have same (c) : Nonempty ({a // χ (a :: u) = c} ≃ {a // χ (a :: v) = c}) := by
    have := hχ.ncard_eq len.1 len.2 e c
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
    exact Finite.card_eq.1 this
  exact ⟨ofFiberEquiv (f := fun a => χ (a :: u)) (g := fun a => χ (a :: v)) fun c => (same c).some,
    fun a => (ofFiberEquiv_map (f := fun a => χ (a :: u)) (g := fun a => χ (a :: v)) _ a).symm⟩

/-- Every extension of a tuple has a counterpart at any other tuple of the same color. -/
theorem extend (hχ : IsCoherent w χ) (e : χ u = χ v) (a : V) (len : u.length < w ∧ v.length < w := by lengths) :
    ∃ b, χ (a :: u) = χ (b :: v) :=
  let ⟨σ, h⟩ := hχ.exists_perm e len
  ⟨σ a, h a⟩

/-- Sets that are defined in the same way over two tuples of the same color have the same size. -/
theorem card_eq (hχ : IsCoherent w χ) (e : χ u = χ v) {s t : Finset V}
    (h : ∀ a b, χ (a :: u) = χ (b :: v) → (a ∈ s ↔ b ∈ t)) (len : u.length < w ∧ v.length < w := by lengths) :
    #s = #t :=
  let ⟨σ, hσ⟩ := hχ.exists_perm e len
  card_equiv σ fun a => h a _ (hσ a)

/-- The colors over `u` form a coherent configuration on a set of points, provided that each of these points sees which
others belong to the set. -/
theorem restrict (hχ : IsCoherent (w + u.length) χ) (f : W ↪ V)
    (closed : 2 ≤ w → ∀ a a' b b', χ (f b :: f a :: u) = χ (b' :: f a' :: u) → ∃ c, f c = b') :
    IsCoherent w fun z : List W => χ (z.map f ++ u) := by
  have short {z : List W} (h : z.length ≤ w) : (z.map f ++ u).length ≤ w + u.length := by lengths
  have length_eq {x y : List W} (hx : x.length ≤ w) (hy : y.length ≤ w) (e : χ (x.map f ++ u) = χ (y.map f ++ u)) :
      x.length = y.length := by simpa using hχ.length_eq (short hx) (short hy) e
  refine ⟨length_eq, fun {x y} hx hy e p hp q hq => ?_, fun {x y} hx hy e z sub hz => ?_, fun {x y} hx hy e c => ?_⟩
  · have mem {p} (hp : p ∈ x.zip y) : (f p.1, f p.2) ∈ (x.map f ++ u).zip (y.map f ++ u) := by
      rw [List.zip_append (by simpa using length_eq hx hy e), List.zip_map]
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    simpa only [f.injective.eq_iff] using hχ.eq_iff (short hx) (short hy) e _ (mem hp) _ (mem hq)
  · have same := length_eq hx hy e
    rw [List.map_map, List.map_map]
    refine hχ.sub_map (s := x.zip y) ?_ sub (by rw [List.length_zip]; omega)
    rwa [← List.map_map, ← List.map_map, List.map_fst_zip same.le, List.map_snd_zip same.ge]
  · have le {x y : List W} (hx : x.length < w) (hy : y.length < w) (e : χ (x.map f ++ u) = χ (y.map f ++ u)) :
        {a | χ ((a :: x).map f ++ u) = c}.ncard ≤ {a | χ ((a :: y).map f ++ u) = c}.ncard := by
      have same := length_eq hx.le hy.le e
      obtain ⟨σ, hσ⟩ := hχ.exists_perm e
      obtain _ | ⟨a, x⟩ := x
      · rw [List.length_eq_zero_iff.1 same.symm]
      obtain _ | ⟨a', y⟩ := y
      · cases same
      rw [List.length_cons] at hx hy
      rw [← Set.ncard_image_of_injective _ (σ.injective.comp f.injective),
        ← Set.ncard_image_of_injective {a | χ ((a :: a' :: y).map f ++ u) = c} f.injective]
      refine Set.ncard_le_ncard ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨b', hb'⟩ := closed (by omega) a a' b (σ (f b)) <| hχ.sub (hσ (f b)) (by
        simp only [List.map_cons, List.cons_append, List.zip_cons_cons]
        rw [List.zip_append (by simpa using same)]
        entries)
      exact ⟨b', (hb' ▸ hσ (f b)).symm.trans hb, hb'⟩
    exact le_antisymm (le hx hy e) (le hy hx e.symm)

/-- Individualizing the points of `u` leaves a coherent configuration on the other points. -/
theorem individualize (hχ : IsCoherent (w + u.length) χ) :
    IsCoherent w fun z : List {a // a ∉ u} => χ (z.map Subtype.val ++ u) :=
  hχ.restrict ⟨Subtype.val, Subtype.val_injective⟩ fun _ _ _ b b' e =>
    have e' : χ (b.1 :: u) = χ (b' :: u) := hχ.sub (u := b.1 :: _ :: u) e
    ⟨⟨b', fun h => b.2 ((hχ.mem_iff e').2 h)⟩, rfl⟩

end IsCoherent

end GraphIsomorphism
