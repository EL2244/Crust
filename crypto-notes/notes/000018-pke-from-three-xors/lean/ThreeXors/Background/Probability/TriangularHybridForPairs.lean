import Mathlib
import ThreeXors.Background.Probability.UniformOnSubspace
import Foundations.Prob.Hiding

/-! # Triangular replacement for two families of strings

Forms of Lemma 12.19(g) and Lemma 12.21 for strings that look uniform on subspaces. Two families of strings look jointly
uniform if each string looks uniform over its own key and otherwise depends only on keys of smaller rank
(`indist_unifOn_triangular_pair`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

variable {s : ℕ} {ε δ : ℝ}

section Pair
variable {M N : Type} [AddCommGroup M] [Module F2 M] [Finite M] [AddCommGroup N] [Module F2 N] [Finite N]
  {V : Submodule F2 M} {W : Submodule F2 N}

/-- A uniform element of a product of two subspaces is a pair of independent uniform elements. -/
theorem unifOn_prod (V : Submodule F2 M) (W : Submodule F2 N) : unifOn (V.prod W) = (unifOn V).prod (unifOn W) :=
  .trans (law_eq_unifOn (V := V.prod W) (.mk' (fun p : V × W => ((p.1 : M), (p.2 : N))) fun _ _ => rfl) fun y =>
    ⟨fun h => ⟨(⟨y.1, h.1⟩, ⟨y.2, h.2⟩), rfl⟩, fun ⟨p, e⟩ => e ▸ ⟨p.1.2, p.2.2⟩⟩).symm (law_pair _ _)

/-- Suppose the first string looks uniform, and the second looks uniform for every fixing of the coins of the
first. Then the pair looks uniform. -/
theorem indist_unifOn_prod [Bits M] [Bits N] {Ξ Ω : Type} [Finite Ξ] [Nonempty Ξ] [Finite Ω] [Nonempty Ω] {f : Ξ → M}
    {g : Ξ → Ω → N} (hf : law f ≈[s, ε] unifOn V) (hg : ∀ ξ, law (g ξ) ≈[s, δ] unifOn W) :
    (law fun p : Ξ × Ω => (f p.1, g p.1 p.2)) ≈[s, ε + δ] unifOn (V.prod W) := by
  rw [law_prod, unifOn_prod]
  exact Indist.pair (unif Ξ) (f := fun ξ => law (g ξ)) hf hg

end Pair

variable {I J : Type} [Fintype I] [Fintype J] {K M : I → Type} {L N : J → Type} [∀ i, Finite (K i)]
  [∀ i, Nonempty (K i)] [∀ j, Finite (L j)] [∀ j, Nonempty (L j)] [∀ i, AddCommGroup (M i)] [∀ i, Module F2 (M i)]
  [∀ i, Finite (M i)] [∀ i, Bits (M i)] [∀ j, AddCommGroup (N j)] [∀ j, Module F2 (N j)] [∀ j, Finite (N j)]
  [∀ j, Bits (N j)] {V : ∀ i, Submodule F2 (M i)} {W : ∀ j, Submodule F2 (N j)}

/-- Lemma 12.21 for two families of keys and strings. Each string is a function of its own key whose output looks
uniform, and the function is determined by the keys of smaller rank in both families. Then all strings look jointly
uniform. -/
theorem indist_unifOn_triangular_pair (rk : I → ℕ) (rk' : J → ℕ) {f : (∀ i, K i) × (∀ j, L j) → ∀ i, K i → M i}
    {g : (∀ i, K i) × (∀ j, L j) → ∀ j, L j → N j} (hf : ∀ k i, law (f k i) ≈[s, ε] unifOn (V i))
    (hg : ∀ k j, law (g k j) ≈[s, ε] unifOn (W j))
    (dep : ∀ i k k', (∀ i', rk i' < rk i → k.1 i' = k'.1 i') → (∀ j, rk' j < rk i → k.2 j = k'.2 j) → f k i = f k' i)
    (dep' : ∀ j k k', (∀ i, rk i < rk' j → k.1 i = k'.1 i) → (∀ j', rk' j' < rk' j → k.2 j' = k'.2 j') →
      g k j = g k' j) :
    (law fun k : (∀ i, K i) × ∀ j, L j => (fun i => f k i (k.1 i), fun j => g k j (k.2 j)))
      ≈[s, (Fintype.card I + Fintype.card J) * ε] unifOn ((Submodule.pi Set.univ V).prod (.pi Set.univ W)) := by
  classical
  -- Combine the keys and strings into a single family over the disjoint union of the index sets.
  let C : I ⊕ J → Type := Sum.elim K L
  let C' : I ⊕ J → Type := Sum.elim (V ·) (W ·)
  let A : I ⊕ J → Type := Sum.elim M N
  have : ∀ o, Finite (C o) := Sum.rec ‹_› ‹_›
  have : ∀ o, Nonempty (C o) := Sum.rec ‹_› ‹_›
  have : ∀ o, Finite (C' o) := Sum.rec (fun i => inferInstanceAs (Finite (V i))) fun j => inferInstanceAs (Finite (W j))
  have : ∀ o, Nonempty (C' o) := Sum.rec (fun i => ⟨(0 : V i)⟩) fun j => ⟨(0 : W j)⟩
  let : ∀ o, Bits (A o) := Sum.rec ‹_› ‹_›
  let e : (∀ o, C o) ≃ (∀ i, K i) × ∀ j, L j := Equiv.sumPiEquivProdPi C
  let e' : (∀ o, C' o) ≃ (∀ i, V i) × ∀ j, W j := Equiv.sumPiEquivProdPi C'
  let F (k : ∀ o, C o) : ∀ o, C o → A o := Sum.rec (f (e k)) (g (e k))
  let Y : ∀ o, C' o → A o := Sum.rec (fun _ => Subtype.val) fun _ => Subtype.val
  have same (o k k') (h : ∀ o', Sum.elim rk rk' o' < Sum.elim rk rk' o → k o' = k' o') : F k o = F k' o := by
    cases o
    exacts [dep _ _ _ (fun i => h (.inl i)) fun j => h (.inr j), dep' _ _ _ (fun i => h (.inl i)) fun j => h (.inr j)]
  -- Apply triangular replacement to that family.
  have main := Indist.triangular (Sum.elim rk rk') (P := fun k o => F k o (k o)) (Y := Y) (e := fun _ => ε) (s := s)
    (fun o k k' own earlier => by rw [own, same o k k' earlier]) fun o k => by
      have fixed (c) : F (Function.update k o c) o = F k o :=
        same o _ _ fun o' h => Function.update_of_ne (by rintro rfl; exact h.false) ..
      simp only [fixed, Function.update_self]
      cases o
      exacts [hf _ _, hg _ _]
  -- Separate the two families again, which is a projection.
  have split := main.map_proj (f := fun w => ((fun i => w (.inl i) : ∀ i, M i), (fun j => w (.inr j) : ∀ j, N j)))
    (.prodMk (.pi fun i => .apply (δ := A) (.inl i)) (.pi fun j => .apply (δ := A) (.inr j)))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_sum, Nat.cast_add] at split
  rw [unifOn_prod, ← unifOn_pi, ← unifOn_pi, ← law_pair, ← law_equiv e, ← law_equiv e']
  exact split

end Pke.Keys
