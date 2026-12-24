import Foundations.PolyTime.Program.Tests
import Foundations.Extra

/-! The predicate `UProducts` says that a function is a sum, over guesses, of products with one program per view,
where the programs are computable in polynomial time. Such functions are closed under multiplication, under
summation over further guesses, and under enlarging the set of guessed bits. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif

universe u

variable {α α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω Lx β G G' ι : α → Type} [∀ a, Coded (Lx a)]
  [∀ a, Fintype (Lx a)] [∀ a, Bits (β a)] [∀ a, Coded (Idx (β a))] [∀ a, Coded (G a)] [∀ a, Fintype (G a)]
  [∀ a, DecidableEq (G a)] [∀ a, Coded (G' a)] [∀ a, Fintype (G' a)] [∀ a, DecidableEq (G' a)] [∀ a, Coded (ι a)]
  [∀ a, Fintype (ι a)]

/-- `f` is the sum, over guesses in `G → F2`, of products having one computed program of size `S` for
each of the views `v`. -/
def UProducts (e : α → Unif.Tree) (v : ∀ a, Lx a → Ω a → β a) (G : α → Type) [∀ a, Coded (G a)] [∀ a, Fintype (G a)]
    [∀ a, DecidableEq (G a)] (S : α → ℕ) (f : ∀ a, Ω a → F2) : Prop :=
  ∃ χ : ∀ a, (G a → F2) → Lx a → β a → F2,
    UProg (ext e fun a => (G a → F2) × Lx a) (fun p => χ p.1 p.2.1 p.2.2) (fun p => S p.1) ∧
    ∀ a x, f a x = ∑ ν, ∏ l, χ a ν l (v a l x)

variable {v : ∀ a, Lx a → Ω a → β a} {S T : α → ℕ} {f g : ∀ a, Ω a → F2}

theorem UProducts.congr (h : UProducts e v G S f) (eq : ∀ a x, g a x = f a x) : UProducts e v G S g :=
  let ⟨χ, hχ, h⟩ := h
  ⟨χ, hχ, fun a x => (eq a x).trans (h a x)⟩
theorem UProducts.mono (h : UProducts e v G S f) (le : ∀ a, S a ≤ T a) : UProducts e v G T f :=
  let ⟨χ, hχ, h⟩ := h
  ⟨χ, hχ.mono fun p => le p.1, h⟩

/-- A product of programs, each placed on a computed view. -/
theorem UProducts.prod (hι : Listed e ι) (hβ : Listed e fun a => Idx (β a)) {pos : ∀ a, ι a → Lx a}
    (hpos : PTime (ext e ι) fun p => pos p.1 p.2) {q : ∀ a, ι a → β a → F2}
    (hq : UProg (ext e ι) (fun p => q p.1 p.2) fun p => S p.1) :
    UProducts e v (fun _ => Empty) (fun a => Fintype.card (ι a) * S a) fun a x => ∏ i, q a i (v a (pos a i) x) := by
  classical
  refine ⟨fun a _ l y => ∏ i with pos a i = l, q a i y,
    (UProg.prod_const (e := ext e fun a => (Empty → F2) × Lx a) (f := fun p => q p.1)
      (s := fun p => Finset.univ.filter fun i => pos p.1 i = p.2.2) (S := fun p => S p.1) (hβ.pull _ ptree_ext)
      (by ptime) (hq.pull _ ((ptree_ext.ext_map ι).pull _ ptree_sub))).mono
      fun p => Nat.mul_le_mul_right _ (Finset.card_le_univ _), fun a x => ?_⟩
  beta_reduce
  rw [Fintype.sum_unique, ← Finset.prod_fiberwise _ (pos a)]
  exact Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun i hi => (Finset.mem_filter.1 hi).2 ▸ rfl

theorem UProducts.const [∀ a, Nonempty (Lx a)] (hL : Listed e Lx) (hβ : Listed e fun a => Idx (β a)) {c : α → F2}
    (hc : PTime e c) : UProducts e v (fun _ => Empty) (fun _ => 1) fun a _ => c a := by
  obtain ⟨l, hl, -⟩ := PDec.exists_ptime (p := fun _ _ => True) hL (.const _) (by simp)
  simpa using UProducts.prod (v := v) (S := fun _ => 1) (q := fun a (_ : Unit) _ => c a) (pos := fun a _ => l a)
    (.const _) hβ hl.weaken (UAffine.fixed (hβ.pull _ ptree_ext) (.const _) hc.weaken).uProg

/-- Summation over additional guesses. -/
theorem UProducts.sum {f : ∀ p : Σ a, G a → F2, Ω p.1 → F2}
    (h : UProducts (ext e fun a => G a → F2) (fun p => v p.1) (fun p => G' p.1) (fun p => S p.1) f) :
    UProducts e v (fun a => G a ⊕ G' a) S fun a x => ∑ μ, f ⟨a, μ⟩ x := by
  obtain ⟨χ, hχ, eq⟩ := h
  have both : Listed (ext e fun a => (G a ⊕ G' a → F2) × Lx a) fun p => G p.1 ⊕ G' p.1 := PTime.var.fst.listed
  have left := both.of_sum_left
  have right := both.of_sum_right
  refine ⟨fun a ν => χ ⟨a, fun i => ν (.inl i)⟩ fun i => ν (.inr i),
    hχ.pull (fun p : Σ a, (G a ⊕ G' a → F2) × Lx a => ⟨⟨p.1, fun i => p.2.1 (.inl i)⟩, fun i => p.2.1 (.inr i), p.2.2⟩)
      ((ptree_ext.node (show PTime _ _ by ptime)).node (show PTime _ _ by ptime)), fun a x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow ..).symm.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun μ _ => eq ⟨a, μ⟩ x

theorem UProducts.mul (hf : UProducts e v G S f) (hg : UProducts e v G' T g) :
    UProducts e v (fun a => G a ⊕ G' a) (fun a => S a + T a) fun a x => f a x * g a x := by
  obtain ⟨χ, hχ, eq⟩ := hf
  obtain ⟨ψ, hψ, eq'⟩ := hg
  refine (UProducts.sum (f := fun p x => (∏ l, χ p.1 p.2 l (v p.1 l x)) * g p.1 x)
    ⟨fun p ν l y => χ p.1 p.2 l y * ψ p.1 ν l y, .mul ?_ ?_, fun p x => ?_⟩).congr
    fun a x => by rw [eq, Finset.sum_mul]
  · exact hχ.pull (fun p : Σ p : Σ a, G a → F2, (G' p.1 → F2) × Lx p.1 => ⟨p.1.1, p.1.2, p.2.2⟩)
      (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd.snd))
  · exact hψ.pull _ (ptree_ext.ext_map _)
  · simp only [eq', Finset.mul_sum, Finset.prod_mul_distrib]

/-- Reindexing the guesses by a larger type, with the unused ones forced to be zero. -/
theorem UProducts.embed [∀ a, Nonempty (Lx a)] (h : UProducts e v G S f) (hG : Listed e G) (hG' : Listed e G')
    (card : ∀ a, Fintype.card (G a) ≤ Fintype.card (G' a)) : UProducts e v G' (fun a => S a + 1) f := by
  classical
  obtain ⟨χ, hχ, eq⟩ := h
  obtain ⟨φ, hφ⟩ := hG.exists_embedding hG' (by simpa using card)
  have χφ := hχ.pull (fun p : Σ a, (G' a → F2) × Lx a => ⟨p.1, fun i => p.2.1 (φ p.1 i), p.2.2⟩)
    (ptree_ext.node (show PTime _ _ by ptime))
  refine ⟨fun a ν l y => χ a (fun i => ν (φ a i)) l y * if ∀ k, (∀ i, φ a i ≠ k) → ν k = 0 then 1 else 0,
    χφ.mul (UAffine.fixed χφ.listed (.const _) (by ptime)).uProg, fun a x => ?_⟩
  have pos : Fintype.card (Lx a) ≠ 0 := Fintype.card_ne_zero
  simp only [eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ite_pow, one_pow, zero_pow pos]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun ν => Function.extend (φ a) ν 0) (fun ν i => ν (φ a i)) (fun ν _ => ?_) (by simp)
    (fun ν _ => funext fun i => (φ a).injective.extend_apply ..) (fun ν hν => funext fun k => ?_) fun ν _ => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k hk => Function.extend_apply' _ _ _ (not_exists.2 hk)⟩
  · by_cases hk : ∃ i, φ a i = k
    · obtain ⟨i, rfl⟩ := hk
      exact (φ a).injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hk).trans ((Finset.mem_filter.1 hν).2 k (not_exists.1 hk)).symm
  · simp only [(φ a).injective.extend_apply]

end Pke.UNormalForm
