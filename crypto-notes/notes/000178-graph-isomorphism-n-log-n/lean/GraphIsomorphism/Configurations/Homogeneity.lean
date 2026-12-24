import GraphIsomorphism.Configurations.Basic
import GraphIsomorphism.Configurations.Tuples

/-!
# Homogeneous sets

If a set is `h`-homogeneous, then a count that involves at most `h` of its points does not change when these are
replaced by others (`Homogeneous.sum_eq`). This stands in for a symmetric group in Sections 8 and 9.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset

variable {V C M : Type} [AddCommMonoid M] {w h l : ℕ} {χ : List V → C} {u v : List V} {Δ : Finset V}

theorem Homogeneous.mono (hΔ : Homogeneous χ h Δ) (le : l ≤ h) : Homogeneous χ l Δ :=
  fun u v nu nv su sv len => hΔ u v nu nv su sv (len.trans le)

theorem homogeneous_zero : Homogeneous χ 0 Δ := fun u v _ _ _ _ hu hv => by
  rw [List.eq_nil_of_length_eq_zero (l := u) (by omega), List.eq_nil_of_length_eq_zero (l := v) (by omega)]

/-- There is a last length at which all tuples look alike. -/
theorem Homogeneous.exists_last (hΔ : Homogeneous χ l Δ) (differ : ¬Homogeneous χ w Δ) :
    ∃ h, l ≤ h ∧ h < w ∧ Homogeneous χ h Δ ∧ ¬Homogeneous χ (h + 1) Δ := by
  obtain ⟨h, alike, next⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun h => ¬Homogeneous χ h Δ)
    (not_not.2 homogeneous_zero) ⟨w, differ⟩
  rw [not_not] at alike
  exact ⟨h, not_lt.1 fun lt => next (hΔ.mono lt), not_le.1 fun le => differ (alike.mono le), alike, next⟩

/-- Within a homogeneous set, the color of a tuple depends only on which of its entries are equal. -/
theorem Homogeneous.map_eq (hΔ : Homogeneous χ h Δ) (hχ : IsCoherent h χ) (π : Perm V) (len : u.length ≤ h)
    (inside : ∀ a ∈ u, a ∈ Δ ∧ π a ∈ Δ) : χ (u.map π) = χ u := by
  classical
  have short := u.dedup_sublist.length_le
  have e : χ (u.dedup.map π) = χ u.dedup :=
    hΔ _ _ (u.nodup_dedup.map π.injective) u.nodup_dedup
      (List.forall_mem_map.2 fun a ha => (inside a (List.mem_dedup.1 ha)).2)
      (fun a ha => (inside a (List.mem_dedup.1 ha)).1) (by lengths) (by lengths)
  have e : χ (u.dedup.map π ++ []) = χ (u.dedup.map id ++ []) := by simpa using e
  simpa using hχ.sub_map (t := u) e fun _ => List.mem_dedup.2

variable [Fintype V]

/-- At the first length where tuples differ, the difference shows among the extensions of any one tuple. -/
theorem Homogeneous.exists_ne (alike : Homogeneous χ h univ) (hχ : IsCoherent w χ)
    (differ : ¬Homogeneous χ (h + 1) univ) (lt : h < w) (nodup : u.Nodup) (len : u.length = h) :
    ∃ a b, a ∉ u ∧ b ∉ u ∧ χ (a :: u) ≠ χ (b :: u) := by
  by_contra! same
  have occurs (x : List V) (nx : x.Nodup) (hx : x.length = h + 1) : ∃ b, b ∉ u ∧ χ x = χ (b :: u) := by
    obtain ⟨a, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
    have hx : x.length = h := Nat.succ.inj hx
    rw [List.nodup_cons] at nx
    obtain ⟨b, e⟩ := hχ.extend (alike x u nx.2 nodup (by simp) (by simp) hx.le (by omega)) a
    exact ⟨b, fun hb => nx.1 ((hχ.mem_iff e).2 hb), e⟩
  refine differ fun x y nx ny sx sy hx hy => ?_
  obtain short | long := Nat.le_or_eq_of_le_succ hx
  · exact alike x y nx ny sx sy short hy
  · obtain ⟨a, ha, ea⟩ := occurs x nx long
    obtain ⟨b, hb, eb⟩ := occurs y ny (hy.trans long)
    rw [ea, eb, same a b ha hb]

/-- Tuples can differ first at length `h + 1` only if there are that many points. -/
theorem Homogeneous.exists_nodup (alike : Homogeneous χ h univ) (differ : ¬Homogeneous χ (h + 1) univ) :
    ∃ u : List V, u.Nodup ∧ u.length = h + 1 := by
  by_contra! none
  exact differ fun x y nx ny sx sy hx => alike x y nx ny sx sy (by have := none x nx; omega)

/-- Coherence: a sum over the extensions of a tuple depends only on the color of the tuple. -/
theorem IsCoherent.sum_eq (hχ : IsCoherent w χ) (e : χ u = χ v) {f g : List V → M}
    (same : ∀ z z', z.length = l → z'.length = l → χ (z ++ u) = χ (z' ++ v) → f z = g z')
    (len : l + u.length ≤ w ∧ l + v.length ≤ w) : ∑ z ∈ tuples V l, f z = ∑ z ∈ tuples V l, g z := by
  induction l generalizing f g with
  | zero => simpa [tuples] using same [] [] rfl rfl e
  | succ l ih =>
    rw [sum_tuples_succ, sum_tuples_succ]
    refine ih (fun z z' hz hz' e' => ?_) (by omega)
    obtain ⟨σ, hσ⟩ := hχ.exists_perm e'
    exact Fintype.sum_equiv σ _ _ fun a => same _ _ (by lengths) (by lengths) (hσ a)

/-- A sum over all tuples `z`, whose terms depend on the colors over `z` of tuples from a small set `S`, is unchanged
when `S` is moved within a homogeneous set. -/
theorem Homogeneous.sum_eq (hΔ : Homogeneous χ h Δ) (hχ : IsCoherent w χ) (len : l + h ≤ w) (π : Perm V) (S : Finset V)
    (small : #S ≤ h) (inside : ∀ a ∈ S, a ∈ Δ ∧ π a ∈ Δ) {f g : List V → M}
    (same : ∀ z z', z.length = l → z'.length = l →
      (∀ y : List V, (∀ a ∈ y, a ∈ S) → y.length ≤ h → χ (y.map π ++ z) = χ (y ++ z')) → f z = g z') :
    ∑ z ∈ tuples V l, f z = ∑ z ∈ tuples V l, g z := by
  have short : S.toList.length ≤ h := by rwa [length_toList]
  have e := hΔ.map_eq (hχ.mono (by omega)) π short fun a ha => inside a (mem_toList.1 ha)
  refine hχ.sum_eq e (fun z z' hz hz' e' => same z z' hz hz' fun y hy ly => ?_) (by lengths)
  have turned : χ (S.toList.map π ++ z) = χ (S.toList.map id ++ z') := hχ.sub e' (by
    rw [List.map_id, List.zip_append (by simp), List.zip_append (by omega)]
    entries)
  simpa using hχ.sub_map (t := y) turned fun a ha => mem_toList.2 (hy a ha)

end GraphIsomorphism
