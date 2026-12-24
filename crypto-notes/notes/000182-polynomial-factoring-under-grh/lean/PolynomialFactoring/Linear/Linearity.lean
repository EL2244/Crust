import PolynomialFactoring.Linear.Forms
import PolynomialFactoring.Linear.Stabilizer

/-!
# A family of functionals with many additive quadruples is a bilinear form (Lemma 14.1)

One additive quadruple of rank three gives a generic popular pair. Then the stabilizer of the family is the graph of an
invariant form, and the family lies in one of its cosets.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω V B : Type} [Fintype Ω] [Fintype V] [AddCommGroup V] [Coding Ω V] [Coding Ω B] {ℓ : ℕ} [Fact ℓ.Prime]
  {M : Coloring Ω} [M.Hides V] [M.Short 240 B] {b : B} {ξ : V → V →+ ZMod ℓ} {β : V →+ V →+ ZMod ℓ} {g t t' t₀ : V}
  {γ : V →+ ZMod ℓ} (hξ : M.Invariant b fun p : V × V => ξ p.1 p.2)
include hξ

/-- If two independent points of the graph of `ξ` lie in one coset of the graph of a form, then so does their
whole type. -/
theorem IsForm.agrees_on_type (form : M.IsForm b β) (inside : t' - t ∈ M.core V b)
    (agree : ∀ x ∈ M.core V b, ξ t' x - ξ t x = β (t' - t) x) (independent : M.rk t' (t, b) = M.rk t' b) {s : V}
    (same : M.Same (t, b) (s, b)) : ∀ x ∈ M.core V b, ξ s x - ξ t x = β (s - t) x := by
  obtain ⟨f, hf, ef⟩ := form
  let coset (s : V) : Set V := {s' | s' - s ∈ M.core V b ∧ ∀ x ∈ M.core V b, ξ s' x - ξ s x = β (s' - s) x}
  have equal (s s' : V) : coset s = coset s' ↔ s' ∈ coset s := by
    refine ⟨fun e => e ▸ ⟨by simp, by simp⟩, fun k => Set.ext fun z => and_congr ?_ (forall₂_congr fun x hx => ?_)⟩
    · exact ⟨fun m => by simpa using sub_mem m k.1, fun m => by simpa using add_mem m k.1⟩
    · have := k.2 x hx
      simp only [map_sub, AddMonoidHom.sub_apply] at this ⊢
      exact ⟨fun e => by linear_combination e - this, fun e => by linear_combination e + this⟩
  have kernel : M.Invariant b fun p : V × V => coset p.1 = coset p.2 :=
    Invariant.congr
      (f := fun p : V × V => p.2 - p.1 ∈ M.core V b ∧ ∀ x ∈ M.core V b, ξ p.2 x - ξ p.1 x = f (p.2 - p.1) x)
      (by invariant) fun p => propext <| (equal _ _).trans <| and_congr_right fun m => forall₂_congr fun x hx => by
        rw [ef _ m x hx]
  have block := invariant_block kernel ((equal t t').2 ⟨inside, agree⟩) independent
  exact ((equal _ _).1 ((block same).mp rfl).symm).2

variable [Module (ZMod ℓ) V] (deep : 2 * rounds Ω ≤ M.depth)
include deep

/-- A generic popular pair lies on the graph of an invariant form, namely the stabilizer. -/
theorem Popular.exists_form (popular : Popular Ω (M.tp t₀ b) ξ (g, γ)) (generic : M.rk g b = 1) :
    ∃ β, M.IsForm b β ∧ ∀ x ∈ M.core V b, β g x = γ x := by
  have mem := Popular.stabilizes hξ deep popular generic popular
  have sub (p q) := Stabilizes.sub (p := p) (q := q) hξ deep popular generic
  have described := invariant_stabilizes t₀ hξ
  obtain ⟨β, selects, -⟩ := exists_selection ℓ (subgroupOf _ mem sub)
  have value {y ω} (mem : Stabilizes Ω (M.tp t₀ b) ξ (y, ω)) (x) (hx : x ∈ M.core V b) : β y x = ω x :=
    sub_eq_zero.1 <| Stabilizes.eq_zero (ω := β y - ω) hξ deep popular generic
      (by simpa using sub (y, β y) _ (selects _ _ mem) mem) x hx
  -- The stabilizer projects onto an invariant subgroup of rank one, so onto the whole core.
  have onto := Invariant.core_le (M := M) (b := b)
    (P := fun y => ∃ x, ∃ ω, Stabilizes Ω (M.tp t₀ b) ξ (y, ω) ∧ ω x = 0) (by invariant)
    (fun _ _ ⟨_, ω, k, _⟩ ⟨_, ω', k', _⟩ => ⟨0, ω - ω', sub _ _ k k', map_zero _⟩) ⟨0, γ, mem, map_zero _⟩ generic
  refine ⟨β, ⟨fun y x => epsilon fun r => ∃ ω, Stabilizes Ω (M.tp t₀ b) ξ (y, ω) ∧ ω x = r, by invariant,
    fun y hy x hx => ?_⟩, value mem⟩
  obtain ⟨-, ω, k, -⟩ := onto y hy
  obtain ⟨ω, k, e⟩ := epsilon_spec (p := fun r => ∃ ω, Stabilizes Ω (M.tp t₀ b) ξ (y, ω) ∧ ω x = r) ⟨_, ω, k, rfl⟩
  exact (value k x hx).trans e

/-- If the graph of `ξ` has one additive quadruple of rank three, then `ξ` is an invariant form plus a constant. -/
theorem exists_form_of_quadruple (h : Grows (M.tp t₀ b) ξ g γ t) (h' : Grows (M.tp t₀ b) ξ g γ t')
    (three : 2 < M.rk (g, t, t') b) :
    ∃ β, M.IsForm b β ∧ ∀ s ∈ M.tp t₀ b, ∀ x ∈ M.core V b, ξ s x - ξ t x = β (s - t) x := by
  have bounds := And.intro (M.rk_le_one g b) (And.intro (M.rk_le_one t (g, b)) (M.rk_le_one t' (t, g, b)))
  have generic : M.rk g b = 1 := by ranks
  have free : M.rk t (g, b) = 1 := by ranks
  have popular : Popular Ω (M.tp t₀ b) ξ (g, γ) := (invariant_grows hξ h h' (by ranks)).popular h free 0 (by simp)
  obtain ⟨β, form, value⟩ := popular.exists_form hξ deep generic
  have back : M.Determines (t + g, t) g := by simpa using (by determined : M.Determines (t + g, t) (t + g - t))
  exact ⟨β, form, fun s hs => form.agrees_on_type hξ (t' := t + g)
    ((mem_tp.1 h.2.1).symm.trans (mem_tp.1 h.1)).sub_mem_core
    (fun x hx => by rw [add_sub_cancel_left, value x hx, ← h.2.2]; rfl)
    (by ranks only [generic, free, M.rk_le_one t b, M.rk_le_one (t + g) b]) ((mem_tp.1 h.1).symm.trans (mem_tp.1 hs))⟩

end PolynomialFactoring.Coloring
