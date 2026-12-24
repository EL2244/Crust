import Majority.Slack.Faces
import Majority.Slack.Simple

/-!
# Clean pairs, and the forms without peaks

A pair of functions is clean if it has no common edge and no bad face. Here we settle the last case of Lemma 10.9, in
which both functions are ORs of two parities. Either their blocks are disjoint, or the gate is
(a ∨ b) ∧ (¬a ∨ ¬b) = a ⊕ b.
-/

namespace Majority.Slack

variable {ι : Type} [DecidableEq ι] {f g : BoolFn ι} {i j : ι} {x : ι → Bool}

/-- The pair has no common edge and no bad face. -/
structure Clean (f g : BoolFn ι) : Prop where
  no_common : ∀ i x, ¬Common f g i x
  no_bad : ∀ i j x, ¬Bad f g i j x

theorem Clean.symm (h : Clean f g) : Clean g f :=
  ⟨fun i x e => h.no_common i x e.symm, fun i j x e => h.no_bad i j x e.symm⟩

/-- Fact (A): `g` does not change along an `f`-sensitive edge. -/
theorem Clean.edge (h : Clean f g) (sensitive : f (flipAt i x) ≠ f x) : g (flipAt i x) = g x :=
  by_contra fun e => h.no_common i x ⟨sensitive, e⟩

/-- Fact (B): `g` is 1 at the peaks of `f`, which are the paper's doubly pivotal points. -/
theorem Clean.peak (h : Clean f g) (peak : Peak f i j x) : g x = true :=
  by_contra fun e => h.no_bad i j x (.inl ⟨peak, by simpa using e⟩)

/-- `f` is a ∨ b. Since blocks may be empty, this includes the parities and the constants. -/
def IsOr (f : BoolFn ι) : Prop := ∃ π : (ι → Bool) → Fin 2 → Bool, IsBlockMap π ∧ f = fun x => π x 0 || π x 1

private theorem or_eq : ∀ (v : Fin 2 → Bool) (a : Fin 2), (v 0 || v 1) = (v a || v a.rev) := by decide +kernel

variable [Fintype ι] {π σ : (ι → Bool) → Fin 2 → Bool}

/-- Let f = a ∨ b and g = c ∨ d have zeros. If a and c share a variable, then d = ¬b, and so b and d share a variable
too. -/
theorem opposite_blocks (hπ : IsBlockMap π) (hσ : IsBlockMap σ) (clean : Clean (fun x => π x 0 || π x 1) fun x => σ x 0 || σ x 1)
    {y z : ι → Bool} (hy : (π y 0 || π y 1) = false) (hz : (σ z 0 || σ z 1) = false)
    {a c : Fin 2} (shared : ∃ i, InBlock π i a ∧ InBlock σ i c) :
    (∀ x, σ x c.rev = !π x a.rev) ∧ ∃ i, InBlock π i a.rev ∧ InBlock σ i c.rev := by
  obtain ⟨i, ha, hc⟩ := shared
  have rev_ne : ∀ a : Fin 2, a.rev ≠ a := by decide
  -- Where b = d = 0, the shared variable would be sensitive for both functions.
  have cover (x) : π x a.rev = false → σ x c.rev = true := fun hb => by_contra fun hd =>
    clean.no_common i x (by simp only [Common, or_eq (π _) a, or_eq (σ _) c]; simp [ha x, hc x, rev_ne, hb, hd])
  rw [or_eq _ a, Bool.or_eq_false_iff] at hy
  rw [or_eq _ c, Bool.or_eq_false_iff] at hz
  -- Two hyperplanes that do not meet are parallel.
  have opposite (x) : σ x c.rev = !π x a.rev := by
    have h := cover (x + y + z)
    simp only [hπ.map_add_add, hσ.map_add_add, Pi.add_apply, Bool.add_eq_xor] at h
    have hz' : π z a.rev = true := by simpa [hz.2] using cover z
    cases hx : π x a.rev
    · exact cover x hx
    · simpa [hx, hy.2, hz', hz.2, cover y hy.2] using h
  obtain ⟨l, hl⟩ := hπ.exists_inBlock (j := a.rev) fun h => by have := h y z; have := cover z; grind
  exact ⟨opposite, l, hl, hσ.inBlock_of_ne (x := y) (by simp [opposite, hl y])⟩

theorem IsOr.simple_and (hf : IsOr f) (hg : IsOr g) (clean : Clean f g) : Simple fun x => f x && g x := by
  obtain ⟨π, hπ, rfl⟩ := hf
  obtain ⟨σ, hσ, rfl⟩ := hg
  by_cases f_one : ∀ x, (π x 0 || π x 1) = true
  · exact simple_two_blocks hσ fun x y e => by simp only [f_one, e]
  by_cases g_one : ∀ x, (σ x 0 || σ x 1) = true
  · exact simple_two_blocks hπ fun x y e => by simp only [g_one, e]
  simp only [not_forall, Bool.not_eq_true] at f_one g_one
  obtain ⟨⟨y, hy⟩, z, hz⟩ := And.intro f_one g_one
  by_cases overlap : ∃ a c i, InBlock π i a ∧ InBlock σ i c
  · obtain ⟨a, c, shared⟩ := overlap
    obtain ⟨first, shared'⟩ := opposite_blocks hπ hσ clean hy hz shared
    obtain ⟨second, -⟩ := opposite_blocks hπ hσ clean hy hz shared'
    exact simple_two_blocks hπ fun x y e => by simp only [or_eq (σ _) c.rev, first, second, e]
  · refine ⟨4, _, List.mem_cons_self, fun x => ![π x 0, π x 1, σ x 0, σ x 1], fun i => ?_,
      funext fun x => by simp [Complexity.DeMorganFormula.eval]⟩
    rcases hπ i with h | ⟨a, h⟩ <;> rcases hσ i with h' | ⟨c, h'⟩
    · exact .inl fun x => by simp only [h, h']
    · refine .inr ⟨c.addNat 2, fun x => ?_⟩
      simp only [h x, h' x]
      fin_cases c <;> funext j <;> fin_cases j <;> rfl
    · refine .inr ⟨a.castAdd 2, fun x => ?_⟩
      simp only [h x, h' x]
      fin_cases a <;> funext j <;> fin_cases j <;> rfl
    · exact (overlap ⟨a, c, i, h, h'⟩).elim

end Majority.Slack
