import PolynomialFactoring.Algorithm.Family

/-!
# Colorings that counting cannot refine

Such a coloring of the tuples of a family gives a configuration on each fiber. Tuples of length `2 w` are colored for a
configuration of width `w`. The spare room lets every part of a tuple be formed by two operations, copying an entry to
the front and cutting off the end, so that the algorithm need not run through all `w ^ w` ways to form a part.
-/

noncomputable section

namespace PolynomialFactoring

open Finset Classical

/-- On `T`, the value of `col` determines the value of `f`. -/
def Determines {σ γ δ : Type} (T : Finset σ) (col : σ → γ) (f : σ → δ) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, col u = col v → f u = f v

theorem exists_pairs {γ : Type} {u v : List γ} (h : u.length = v.length) :
    ∃ l : List (γ × γ), l.map Prod.fst = u ∧ l.map Prod.snd = v :=
  ⟨u.zip v, List.map_fst_zip h.le, List.map_snd_zip h.ge⟩

namespace Family

variable {K : Type} [Field K] (F : Family K) (W : ℕ) (col : List K → ℕ)

/-- The counting rule does not apply to the coloring `col`. -/
structure Coherent : Prop where
  /-- The color of a tuple determines its length, -/
  length : Determines (F.tuples W) col List.length
  /-- which of its entries are equal, -/
  equalities : ∀ i < W, ∀ j < W, Determines (F.tuples W) col fun u => u.getD i 0 = u.getD j 0
  /-- its color when the end is cut off, -/
  take : ∀ s < W + 1, Determines (F.tuples W) col fun u => col (u.take s)
  /-- its color when an entry is copied to the front, -/
  copy : ∀ i < W, Determines (F.tuples W) col fun u => col ((u.drop i).take 1 ++ u.take (W - 1))
  /-- and the number of its extensions of each color. -/
  counts : ∀ s < W, ∀ k, Determines (F.tuples W) col fun u =>
    #((F.tuples W).filter fun v => (v.length = s + 1 ∧ col v = k) ∧ v.take s = u)

/-- All the points, in all the fibers, have one color. -/
def OneClass : Prop := ∀ x ∈ F.points, ∀ y ∈ F.points, col [y] = col [x]

/-- The points that extend `u` to a tuple of color `k`. -/
def extensions (u : List K) (k : ℕ) : Finset K := F.points.filter fun a => u ++ [a] ∈ F.tuples W ∧ col (u ++ [a]) = k

/-- Two tuples of one class. -/
structure Alike (u v : List K) : Prop where
  left : u ∈ F.tuples W
  right : v ∈ F.tuples W
  eq : col u = col v

variable {F W col} {u v u' v' : List K} {k s w : ℕ} {a b a' b' x : K}

theorem mem_extensions : a ∈ F.extensions W col u k ↔ u ++ [a] ∈ F.tuples W ∧ col (u ++ [a]) = k :=
  mem_filter.trans (and_iff_right_of_imp fun h => (mem_fiber.1 (mem_fiber_of_mem (x := a) h.1 (by simp) (by simp))).1)

namespace Coherent

variable (h : F.Coherent W col)
include h

theorem length_eq (same : F.Alike W col u v) : u.length = v.length := h.length u same.left v same.right same.eq

/-- The class of a tuple determines the classes of its parts. -/
theorem part {l l' : List (K × K)} (same : F.Alike W col (l.map Prod.fst) (l.map Prod.snd)) (sub : l' ⊆ l)
    (room : l'.length + l.length ≤ W) : F.Alike W col (l'.map Prod.fst) (l'.map Prod.snd) := by
  have mem {m : List (K × K)} {f : K × K → K} (hl : l.map f ∈ F.tuples W) (sub : m ⊆ l) (le : m.length ≤ W) :
      m.map f ∈ F.tuples W := mem_tuples_of_subset hl (List.map_subset f sub) (by simpa using le)
  have copied : F.Alike W col ((l' ++ l).map Prod.fst) ((l' ++ l).map Prod.snd) := by
    induction l' with
    | nil => exact same
    | cons p l' ih =>
      rw [List.length_cons] at room
      have ih := ih (List.subset_of_cons_subset sub) (by omega)
      have sub' : p :: l' ++ l ⊆ l := List.append_subset.2 ⟨sub, List.Subset.refl l⟩
      refine ⟨mem same.left sub' (by simp; omega), mem same.right sub' (by simp; omega), ?_⟩
      have short : (l' ++ l).length < W := by simp; omega
      obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (List.mem_append_right l' (sub List.mem_cons_self))
      have := h.copy i (by omega) _ ih.left _ ih.right ih.eq
      simp only [← List.map_drop, ← List.map_take] at this
      rwa [List.drop_eq_getElem_cons hi, eq, List.take_of_length_le (l := l' ++ l) (by omega)] at this
  refine ⟨mem same.left sub (by omega), mem same.right sub (by omega), ?_⟩
  simpa using h.take l'.length (by omega) _ copied.left _ copied.right copied.eq

theorem of_append_left (same : F.Alike W col (u ++ u') (v ++ v')) (len : u'.length = v'.length) :
    F.Alike W col u v := by
  have total := h.length_eq same
  have le := length_le same.left
  simp only [List.length_append] at total le
  refine ⟨mem_tuples_of_sublist same.left (by simp), mem_tuples_of_sublist same.right (by simp), ?_⟩
  have := h.take u.length (by omega) _ same.left _ same.right same.eq
  beta_reduce at this
  rwa [List.take_left, List.take_left' (by omega)] at this

theorem of_append_right (same : F.Alike W col (u ++ u') (v ++ v')) (len : u'.length = v'.length)
    (room : u.length + 2 * u'.length ≤ W) : F.Alike W col u' v' := by
  obtain ⟨l, rfl, rfl⟩ := exists_pairs (h.length_eq (h.of_append_left same len))
  obtain ⟨l', rfl, rfl⟩ := exists_pairs len
  exact h.part (l := l ++ l') (by simpa using same) (by simp) (by simp at room ⊢; omega)

theorem swap_last (same : F.Alike W col (u ++ [a] ++ [b]) (v ++ [a'] ++ [b'])) (room : 2 * (u.length + 2) ≤ W) :
    F.Alike W col (u ++ [b] ++ [a]) (v ++ [b'] ++ [a']) := by
  obtain ⟨l, rfl, rfl⟩ := exists_pairs (h.length_eq (h.of_append_left (h.of_append_left same rfl) rfl))
  simpa using h.part (l := l ++ [(a, a'), (b, b')]) (l' := l ++ [(b, b'), (a, a')]) (by simpa using same) (by simp)
    (by simp at room ⊢; omega)

/-- The class of a tuple determines the number of its extensions to any class. -/
theorem card_extensions (same : F.Alike W col u v) (room : u.length < W) :
    #(F.extensions W col u k) = #(F.extensions W col v k) := by
  have count (u : List K) : #(F.extensions W col u k) =
      #((F.tuples W).filter fun v => (v.length = u.length + 1 ∧ col v = k) ∧ v.take u.length = u) := by
    refine card_bij (fun a _ => u ++ [a]) (fun a ha => by simpa using mem_extensions.1 ha) (by simp) fun v hv => ?_
    obtain ⟨mem, ⟨len, color⟩, start⟩ := mem_filter.1 hv
    obtain ⟨a, ha⟩ : ∃ a, v.drop u.length = [a] := List.length_eq_one_iff.1 (by simp [len])
    obtain rfl : u ++ [a] = v := by simpa only [start, ha] using List.take_append_drop u.length v
    exact ⟨a, mem_extensions.2 ⟨mem, color⟩, rfl⟩
  rw [count, count, ← h.length_eq same]
  exact h.counts _ room k u same.left v same.right same.eq

/-- An extension of one tuple can be matched by an extension of any other tuple of its class. -/
theorem extend (same : F.Alike W col u v) (mem : u ++ [a] ∈ F.tuples W) :
    ∃ b, F.Alike W col (u ++ [a]) (v ++ [b]) := by
  have pos : 0 < #(F.extensions W col u (col (u ++ [a]))) := card_pos.2 ⟨a, mem_extensions.2 ⟨mem, rfl⟩⟩
  rw [h.card_extensions same (by simpa [Nat.succ_le_iff] using length_le mem)] at pos
  obtain ⟨b, hb⟩ := card_pos.1 pos
  exact ⟨b, mem, (mem_extensions.1 hb).1, (mem_extensions.1 hb).2.symm⟩

/-- While the points form one class, every class meets every fiber. So the number of classes is bounded in terms of the
size of one fiber, however many fibers there are. -/
theorem card_classes_le (one : F.OneClass col) (hx : x ∈ F.points) :
    #((F.tuples W).image col) ≤ #(wordsUpTo (F.fiber x) W) := by
  have meets (y : K) (u : List K) (hu : y :: u ∈ F.tuples W) : ∃ v, F.Alike W col (y :: u) (x :: v) := by
    induction u using List.reverseRecOn with
    | nil => exact ⟨[], hu, singleton_mem_tuples (length_le hu) hx,
        one x hx y (mem_fiber.1 (mem_fiber_of_mem (x := y) hu (by simp) (by simp))).1⟩
    | append_singleton u a ih =>
      obtain ⟨v, same⟩ := ih (mem_tuples_of_sublist hu (by simp))
      obtain ⟨b, same⟩ := h.extend same hu
      exact ⟨v ++ [b], same⟩
  refine (card_le_card (image_subset_iff.2 fun u hu => mem_image.2 ?_)).trans (card_image_le (f := col))
  obtain _ | ⟨y, u⟩ := u
  · exact ⟨[], by simp [mem_wordsUpTo], rfl⟩
  · obtain ⟨v, same⟩ := meets y u hu
    exact ⟨x :: v, mem_wordsUpTo.2 ⟨length_le same.right, fun _ => mem_fiber_of_mem same.right (by simp)⟩, same.eq.symm⟩

end Coherent

/-! ## The configuration on a fiber -/

/-- The entries of a tuple of points of one fiber. -/
def entries (u : Fin s → F.fiber x) : List K := List.ofFn fun i => (u i).1

@[simp] theorem length_entries (u : Fin s → F.fiber x) : (entries u).length = s := List.length_ofFn

theorem entries_mem (hx : x ∈ F.points) (u : Fin s → F.fiber x) (le : s ≤ W) : entries u ∈ F.tuples W :=
  mem_tuples.2 ⟨by simpa using le, x, hx, fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact (u i).2⟩

theorem entries_snoc (u : Fin s → F.fiber x) (a : F.fiber x) : entries (Fin.snoc u a) = entries u ++ [a.1] := by
  simp only [entries, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last]

theorem entries_append {t : ℕ} (u : Fin s → F.fiber x) (v : Fin t → F.fiber x) :
    entries (Fin.append u v) = entries u ++ entries v := by
  rw [entries, List.ofFn_add]
  congr 1 <;> refine congrArg List.ofFn (funext fun i => congrArg Subtype.val ?_)
  exacts [Fin.append_left u v i, Fin.append_right u v i]

theorem entries_append_mem (hx : x ∈ F.points) (u v : Fin s → F.fiber x) (le : s + s ≤ W) :
    entries u ++ entries v ∈ F.tuples W := entries_append u v ▸ entries_mem hx _ le

/-- A tuple that is not empty can be extended only inside its own fiber. -/
theorem ncard_extensions (hx : x ∈ F.points) (u : Fin (s + 1) → F.fiber x) (room : s + 1 < W) :
    {a | col (entries (Fin.snoc u a)) = k}.ncard = #(F.extensions W col (entries u) k) := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  congr 1
  ext b
  rw [mem_coe, mem_extensions]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← entries_snoc]
    exact ⟨entries_mem hx _ room, ha⟩
  · rintro ⟨mem, color⟩
    have hb : b ∈ F.fiber x := fiber_eq (u 0).2 ▸ mem_fiber_of_mem mem (by simp [entries]) (by simp)
    exact ⟨⟨b, hb⟩, (congrArg col (entries_snoc ..)).trans color, rfl⟩

/-- The configuration that a coherent coloring gives on the fiber of `x`. -/
def Coherent.configuration (h : F.Coherent (2 * w) col) (hx : x ∈ F.points) : Configuration (F.fiber x) w where
  color u := col (entries u)
  equalities {s u v} hs same i j := by
    have := h.equalities i (by omega) j (by omega) _ (entries_mem hx u (by omega)) _ (entries_mem hx v (by omega)) same
    simpa [entries, Subtype.val_inj] using this
  parts {s t u v} hs ht same π := by
    have alike : F.Alike (2 * w) col _ _ := ⟨entries_mem hx u (by omega), entries_mem hx v (by omega), same⟩
    have := h.part (l := List.ofFn fun i => ((u i).1, (v i).1)) (l' := List.ofFn fun i => ((u (π i)).1, (v (π i)).1))
      (by rw [List.map_ofFn, List.map_ofFn]; exact alike)
      (fun p hp => let ⟨i, hi⟩ := List.mem_ofFn.1 hp; List.mem_ofFn.2 ⟨π i, hi⟩) (by simp; omega)
    rw [List.map_ofFn, List.map_ofFn] at this
    exact this.eq
  counts {s u v} hs same c := by
    obtain _ | s := s
    · rw [Subsingleton.elim u v]
    rw [ncard_extensions (W := 2 * w) hx u (by omega), ncard_extensions (W := 2 * w) hx v (by omega)]
    exact h.card_extensions ⟨entries_mem hx u (by omega), entries_mem hx v (by omega), same⟩ (by simp; omega)

end Family

end PolynomialFactoring
