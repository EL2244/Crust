import MappingClasses.Compute.Promise
import MappingClasses.Circle.Defs

/-!
# Computing with triangulations

A triangulation is stored as its two permutations. We count its vertices as the cycles of their product, and recognize
the codes of triangulations among all strings by checking the axioms.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {A : Type} {e : A → Tree} {T : A → Triangulation}

/-- The two permutations satisfy the axioms of a triangulation. -/
private def IsGluing (g : Σ n, Perm (Fin n) × Perm (Fin n)) : Prop :=
  0 < g.1 ∧ (∀ i, g.2.1 (g.2.1 i) = i) ∧ (∀ i, g.2.1 i ≠ i) ∧ (∀ i, g.2.2 (g.2.2 (g.2.2 i)) = i) ∧ (∀ i, g.2.2 i ≠ i) ∧
    ∀ i j, Relation.ReflTransGen (fun a b => b = g.2.1 a ∨ b = g.2.2 a) i j

/-- The once-punctured torus. -/
instance : Nonempty Triangulation := by
  let rev : Perm (Fin 6) := Equiv.addRight 3
  let next : Perm (Fin 6) := Equiv.addRight 4
  refine ⟨6, rev, next, by decide, by decide, by decide, by decide, by decide, fun i j => ?_⟩
  obtain ⟨k, rfl⟩ := (by decide : ∀ i j, ∃ k : Fin 6, (next ∘ rev)^[k] i = j) i j
  induction k.val with
  | zero => exact .refl
  | succ k ih => exact Function.iterate_succ_apply' (next ∘ rev) k i ▸ (ih.tail (.inl rfl)).tail (.inr rfl)

@[ptime] theorem pdec_sameCycle {n : A → ℕ} {σ : ∀ a, Perm (Fin (n a))} {i j : ∀ a, Fin (n a)} (hn : PTime e n)
    (hσ : PTime e σ) (hi : PTime e i) (hj : PTime e j) : PDec e fun a => (σ a).SameCycle (i a) (j a) := by
  refine .congr (p := fun a => Relation.ReflTransGen (fun i j => j = σ a i) (i a) (j a)) (by polytime) fun a => ?_
  generalize j a = j
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (by simp [pow_succ'])
  · induction h with
    | refl => exact .refl ..
    | tail _ eq ih => exact eq ▸ Perm.sameCycle_apply_right.2 ih

@[ptime] theorem ptime_vertices (hT : PTime e T) : PTime e fun a => (T a).vertices := by
  classical
  refine .congr (f := fun a => (Finset.univ.image fun i => Finset.univ.filter fun j =>
    ((T a).next * (T a).rev).SameCycle i j).card) (by polytime) fun a => ?_
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective, Triangulation.vertices,
    Perm.numCycles]
  congr 1
  ext
  simp

@[ptime] theorem ptime_genus (hT : PTime e T) : PTime e fun a => (T a).genus := by polytime

/-- A triangulation with few edges has a short code. -/
theorem smallIf_size_le {n : A → ℕ} (hn : PBound e n) : SmallIf e fun a (T : Triangulation) => T.size ≤ n a := by
  obtain ⟨b, hb, le⟩ := Bounded.uniform (e := e) (β := fun _ n => Perm (Fin n) × Perm (Fin n)) (by polytime) hn
  refine ⟨_, ((hn.add hn).add hb).add (.const 2), fun a T small => ?_⟩
  have := le a _ small (T.rev, T.next)
  show (enc T.size).size + (enc (T.rev, T.next)).size + 1 ≤ n a + n a + b a + 2
  rw [size_enc_nat]
  omega

@[ptime] theorem recognized_triangulation : Recognized e fun _ => Triangulation :=
  .of_codes (β := fun _ => {g // IsGluing g}) (by polytime)
    (fun _ T => ⟨⟨T.size, T.rev, T.next⟩, T.size_pos, T.rev_rev, T.rev_ne, T.next_next_next, T.next_ne, T.connected⟩)
    (fun _ _ => rfl) fun _ ⟨⟨n, r, s⟩, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨⟨n, r, s, h₁, h₂, h₃, h₄, h₅, h₆⟩, rfl⟩

end MappingClasses
