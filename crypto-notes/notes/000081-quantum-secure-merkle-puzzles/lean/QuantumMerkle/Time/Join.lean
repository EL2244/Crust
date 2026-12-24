import QuantumMerkle.Time.Quick

/-!
# Matching two lists by sorting

One merge of Wagner's algorithm finds the pairs from two lists that have equal keys. The second list is sorted into buckets
by key. The sizes of the buckets tell how many pairs there are, so a merge that would be too long is never carried out.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity.WordRAM

section
variable {β γ : Type}

/-- For each key, the number of elements that have it, and their list. -/
def buckets (key : β → ℕ) (l : List β) (c : ℕ) : ℕ × List β := ((l.filter (key · = c)).length, l.filter (key · = c))

/-- The pairs from two lists that have equal keys. -/
def join (f : β → ℕ) (g : γ → ℕ) (l : List β) (r : List γ) : List (β × γ) := (l ×ˢ r).filter fun z => g z.2 = f z.1

/-- The list, unless it has more than `n` elements. -/
def atMost (n : ℕ) (l : List β) : Option {l : List β // l.length ≤ n} := if le : l.length ≤ n then some ⟨l, le⟩ else none

theorem join_eq_flatMap (f : β → ℕ) (g : γ → ℕ) (l : List β) (r : List γ) :
    join f g l r = l.flatMap fun x => (buckets g r (f x)).2.map (x, ·) := by
  simp [join, buckets, SProd.sprod, List.product, List.filter_flatMap, List.filter_map, Function.comp_def]

end

variable {Γ : Type} [Stored Γ] {β γ : Γ → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)] {T : Γ → ℕ}

/-- Sorting into buckets takes time about the length of the list. -/
theorem fast_buckets {l : ∀ a, List (β a)} {key : ∀ a, β a → ℕ} (hl : Fast T l)
    (hkey : Quick fun z : Σ a, β a => key z.1 z.2) (le : ∀ a, (l a).length ≤ T a) :
    Fast T fun a => buckets (key a) (l a) := by
  let insert (a : Γ) (B : ℕ → ℕ × List (β a)) (x : β a) :=
    Function.update B (key a x) ((B (key a x)).1 + 1, x :: (B (key a x)).2)
  have fold (a) (u : List (β a)) : u.foldl (insert a) (fun _ => (0, [])) = buckets (key a) u.reverse := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u x ih =>
      funext c
      by_cases eq : key a x = c <;> simp [ih, insert, buckets, Function.update_apply, eq, Ne.symm]
  have empty (a) : IsBlank ((0, []) : ℕ × List (β a)) := ⟨⟨rfl, rfl⟩, isBlank_zero.2, isBlank_nil.2⟩
  have step : Quick fun z : Σ a, (ℕ → ℕ × List (β a)) × β a => insert z.1 z.2.1 z.2.2 := by
    have : Quick fun z : Σ a, (ℕ → ℕ × List (β a)) × β a => key z.1 z.2.2 :=
      quick_comp hkey (φ := fun z : Σ a, (ℕ → ℕ × List (β a)) × β a => ⟨z.1, z.2.2⟩) (by fast)
    dsimp only [insert]
    fast
  refine ((hl.reverse le).foldl (z := fun _ _ => (0, [])) insert (fun _ _ => 0) (.blank fun a => (empty a).const)
    ((hl.reverse le).small_one ?_) step.restrict (Within.self.mono (by simpa using le))).congr
    fun a => by rw [fold, List.reverse_reverse]
  rintro a B - time fits _ ⟨u, start, rfl⟩ c
  have := start.length_le
  have := le a
  rw [fold]
  exact ⟨(List.length_filter_le ..).trans (by simp only [List.length_reverse] at *; omega),
    fun x mem => fits x (start.subset (List.mem_reverse.1 (List.mem_filter.1 mem).1))⟩

theorem fast_list_sum {l : Γ → List ℕ} (hl : Fast T l) (le : ∀ a, (l a).length ≤ T a) : Fast T fun a => (l a).sum :=
  (fast_sum.comp ((hl.length le).sigmaMk (δ := fun _ n => Fin n → ℕ) (hl.get le)) le).congr
    fun _ => (Fin.sum_univ_getElem _).symm

/-- Writing out the pairs takes time about their number. -/
theorem fast_pairs {rows : ∀ a, List (β a × List (γ a))} (h : Fast T rows) (le : ∀ a, (rows a).length ≤ T a)
    (le' : ∀ a, ((rows a).map (·.2.length)).sum ≤ T a) : Fast T fun a => (rows a).flatMap fun r => r.2.map (r.1, ·) := by
  have fold {β γ : Type} (u : List (β × List γ)) :
      u.foldl (fun s r => r.2.map (r.1, ·) ++ s) [] = u.reverse.flatMap fun r => r.2.map (r.1, ·) := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u x ih => rw [List.foldl_append, ih]; simp
  have row : Fast (fun z : Σ a, List (β a × γ a) × β a × List (γ a) => z.2.2.2.length)
      fun z => z.2.2.2.map (z.2.2.1, ·) ++ z.2.1 :=
    .append (by fast) (by fast) (by simp)
  refine ((h.reverse le).foldl (fun _ s r => r.2.map (r.1, ·) ++ s) (fun _ r => r.2.length) .nil
    ((h.reverse le).small_one ?_) row.restrict (.add (Within.self.mono (by simpa [List.sum_reverse] using le'))
      (Within.self.mono (by simpa using le)))).congr fun a => by rw [fold, List.reverse_reverse]
  rintro a B - - fits _ ⟨u, start, rfl⟩ z mem
  obtain ⟨r, hr, mem⟩ := List.mem_flatMap.1 (fold u ▸ mem)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
  have := fits r (start.subset (List.mem_reverse.1 hr))
  exact ⟨this.1, this.2 y hy⟩

/-- **One merge.** In time about `T`, two lists of length at most `T` are joined, or found to have more than `T` matches. -/
theorem fast_join {l : ∀ a, List (β a)} {r : ∀ a, List (γ a)} {f : ∀ a, β a → ℕ} {g : ∀ a, γ a → ℕ}
    (hl : Quick l) (hr : Quick r) (hf : Quick fun z : Σ a, β a => f z.1 z.2) (hg : Quick fun z : Σ a, γ a => g z.1 z.2)
    (le : ∀ a, (l a).length ≤ T a) (le' : ∀ a, (r a).length ≤ T a) (hT : Quick T) :
    Fast T fun a => atMost (T a) (join (f a) (g a) (l a) (r a)) := by
  have rows : Fast T fun a => (l a).map fun x => (x, buckets (g a) (r a) (f a x)) := by
    refine (fast_buckets (fast_of_quick hr) hg le').bind (fun a B => (l a).map fun x => (x, B (f a x))) ?_
    have : Quick fun z : Σ z : Σ a, ℕ → ℕ × List (γ a), β z.1 => f z.1.1 z.2 :=
      quick_comp hf (φ := fun z : Σ z : Σ a, ℕ → ℕ × List (γ a), β z.1 => ⟨z.1.1, z.2⟩) (by fast)
    exact (fast_of_quick hl.weaken).map (by fast) fun _ => le _
  have total : Fast T fun a => (join (f a) (g a) (l a) (r a)).length :=
    (fast_list_sum (rows.map (φ := fun _ row => row.2.1) (by fast) (by simpa using le)) (by simpa using le)).congr
      fun a => by simp [join_eq_flatMap, buckets, Function.comp_def]
  refine Fast.dite (.leNat total (fast_of_quick hT)) (.some (.subtypeMk ?_)) .none
  refine (fast_pairs (rows.map (φ := fun _ row => (row.1, row.2.2)) (by fast) (by simpa using le)).restrict
    (fun a => by simpa using le a.1) fun a => ?_).congr fun a => by simp [join_eq_flatMap, List.flatMap_map]
  simpa [join_eq_flatMap, Function.comp_def] using a.2

end QuantumMerkle.Time
