import MappingClasses.Compute.Chords

/-!
# Representatives for the cosets of a subgroup of the modular group

Let `r` be a relation between words in the generators, such as lying in the same coset. We list words one at a time,
each time taking the first extension of a listed word by one letter that is related to no listed word. If the words can
be coloured with `n` colours so that words of the same colour are related, then the list is complete after `n` rounds.
It depends on the relation only, and not on the colouring.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Compressed

/-- The oriented Farey edges have `n` colours, and edges of the same colour lie in one orbit of `H`. This is how an
algorithm is shown that a subgroup of the modular group has index at most `n`. -/
structure Colors (H : Subgroup (Perm Cusp)) (n : ℕ) (c : Chord → ℕ) : Prop where
  lt : ∀ E, c E < n
  mem : ∀ γ ∈ modular, ∀ δ ∈ modular, c (edgeOf γ) = c (edgeOf δ) → γ * δ⁻¹ ∈ H

variable (r : List Bool → List Bool → Prop)

open Classical in
/-- The extensions of the listed words that are related to none of them. The empty word always counts as listed. -/
def fresh (W : List (List Bool)) : List (List Bool) :=
  (([] :: W).flatMap fun u => [u ++ [false], u ++ [true]]).filter fun v => ∀ u ∈ [] :: W, ¬ r v u

/-- The non-empty words that are listed after `n` rounds. -/
def transversal : ℕ → List (List Bool)
  | 0 => []
  | n + 1 => transversal n ++ (fresh r (transversal n)).take 1

variable {r} {W : List (List Bool)} {v : List Bool} {n m : ℕ}

theorem mem_fresh : v ∈ fresh r W ↔ (∃ u ∈ [] :: W, ∃ g, v = u ++ [g]) ∧ ∀ u ∈ [] :: W, ¬ r v u := by
  unfold fresh
  generalize [] :: W = L
  simp

theorem pairwise_transversal (n : ℕ) : ([] :: transversal r n).Pairwise fun u v => ¬ r v u := by
  induction n with
  | zero => simp [transversal]
  | succ n ih =>
    rw [transversal, ← List.cons_append, List.pairwise_append]
    exact ⟨ih, by cases fresh r (transversal r n) <;> simp,
      fun u hu v hv => (mem_fresh.1 (List.mem_of_mem_take hv)).2 u hu⟩

theorem transversal_of_le (done : fresh r (transversal r n) = []) (le : n ≤ m) : transversal r m = transversal r n := by
  induction le with
  | refl => rfl
  | step _ ih => simp [transversal, ih, done]

/-- The listed words have different colours, so the search ends. -/
theorem fresh_transversal {c : List Bool → ℕ} (lt : ∀ u, c u < n) (related : ∀ u v, c u = c v → r u v) :
    fresh r (transversal r n) = [] := by
  by_contra more
  have length (k : ℕ) (le : k ≤ n) : (transversal r k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have : fresh r (transversal r k) ≠ [] := fun done => more (by rwa [transversal_of_le done (by omega)])
      simpa [transversal, ih (by omega)] using Nat.succ_le_of_lt (List.length_pos_iff.2 this)
  have nodup : (([] :: transversal r n).map c).Nodup :=
    List.pairwise_map.2 ((pairwise_transversal n).imp fun h eq => h (related _ _ eq.symm))
  simpa [length n le_rfl] using (nodup.subperm (List.forall_mem_map.2 fun u _ => List.mem_range.2 (lt u))).length_le

/-- When the search has ended, every coset has a representative. -/
theorem exists_representative {H : Subgroup (Perm Cusp)} (done : fresh r W = [])
    (mem : ∀ u v, r u v → spell u * (spell v)⁻¹ ∈ H) {γ : Perm Cusp} (hγ : γ ∈ modular) :
    ∃ u ∈ [] :: W, γ * (spell u)⁻¹ ∈ H := by
  refine modular_induction (P := fun γ => ∃ u ∈ [] :: W, γ * (spell u)⁻¹ ∈ H) ⟨[], by simp, by simp⟩ ?_ hγ
  rintro γ - g ⟨u, hu, h⟩
  by_contra! none
  refine List.not_mem_nil (done ▸ mem_fresh.2 ⟨⟨u, hu, g, rfl⟩, fun v hv related => none v hv ?_⟩)
  simpa [mul_assoc] using mul_mem h (mem _ _ related)

@[ptime] theorem ptime_transversal {A : Type} {e : A → Tree} {r : A → List Bool → List Bool → Prop} {n : A → ℕ}
    (hr : PDec (ext e fun _ => List Bool × List Bool) fun p => r p.1 p.2.1 p.2.2) (hn : PTime e n) :
    PTime e fun a => transversal (r a) (n a) := by
  have short (r) (k : ℕ) : (transversal r k).length ≤ k ∧ ∀ u ∈ [] :: transversal r k, u.length ≤ k := by
    induction k with
    | zero => simp [transversal]
    | succ k ih =>
      rw [transversal, ← List.cons_append]
      refine ⟨by simp; omega, fun v hv => (List.mem_append.1 hv).elim (fun h => (ih.2 v h).trans k.le_succ) fun h => ?_⟩
      obtain ⟨u, hu, g, rfl⟩ := (mem_fresh.1 (List.mem_of_mem_take h)).1
      simpa using ih.2 u hu
  exact PTime.recursion (σ := fun a => transversal (r a)) (fun a _ W => W ++ (fresh (r a) W).take 1) (fun _ _ => rfl)
    (.list hn.pbound (.length_le hn.pbound (by polytime)))
    (fun a k le => ⟨(short _ k).1.trans le, fun u hu => ((short _ k).2 u (.tail _ hu)).trans le⟩) hn (.const [])
      (by polytime)

end Compressed

end MappingClasses
