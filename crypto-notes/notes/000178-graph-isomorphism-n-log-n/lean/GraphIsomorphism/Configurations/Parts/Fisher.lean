import GraphIsomorphism.Configurations.Homogeneity

/-!
# A Fisher inequality (Lemma 9.3)

If `j` points cut a highly homogeneous set `Δ` into two pieces of at least `2j` points each, then `Δ` has only about
`j √|V|` points. The proof exhibits `q ^ (2j)` orthogonal functions on the `|V| ^ j` tuples of length `j`.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset

/-- There are at most as many orthogonal functions on a set as it has elements. -/
theorem card_le_of_orthogonal {ι κ : Type} [Fintype ι] (s : Finset κ) (f : ι → κ → ℚ)
    (orthogonal : ∀ i j, i ≠ j → ∑ x ∈ s, f i x * f j x = 0) (nonzero : ∀ i, ∑ x ∈ s, f i x * f i x ≠ 0) :
    Fintype.card ι ≤ #s := by
  have independent : LinearIndependent ℚ fun i (x : s) => f i x :=
    LinearMap.linearIndependent_of_isOrthoᵢ (B := dotProductBilin ℚ ℚ)
      (fun i j ne => (sum_coe_sort s fun x => f i x * f j x).trans (orthogonal i j ne))
      fun i => (sum_coe_sort s fun x => f i x * f i x).trans_ne (nonzero i)
  simpa using independent.fintype_card_le_finrank

variable {V C ι : Type} {χ : List V → C}

/-- For pairs of points `x (i, true)` and `x (i, false)`, the product of the differences that `g` sees over `v`. -/
def contrast [Fintype ι] (χ : List V → C) (g : C → ℚ) (x : ι × Bool → V) (v : List V) : ℚ :=
  ∏ i, (g (χ (x (i, true) :: v)) - g (χ (x (i, false) :: v)))

/-- Exchanging the points of one pair changes the sign. -/
theorem contrast_swap [Fintype ι] [DecidableEq V] (g : C → ℚ) {x : ι × Bool → V} (inj : x.Injective) (i : ι)
    (v : List V) : contrast χ g (swap (x (i, true)) (x (i, false)) ∘ x) v = -contrast χ g x v := by
  classical
  rw [contrast, contrast, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
  refine congrArg₂ _ (by simp) (prod_congr rfl fun j hj => ?_)
  have fixed (b) : swap (x (i, true)) (x (i, false)) (x (j, b)) = x (j, b) := by
    apply swap_apply_of_ne_of_ne <;> simp [inj.eq_iff, ne_of_mem_erase hj]
  simp only [Function.comp_apply, fixed]

/-- **The inequality behind Lemma 9.3.** -/
theorem fisher [Fintype V] {w j q : ℕ} {Δ : Finset V} {u : List V} (hχ : IsCoherent w χ) (hΔ : Homogeneous χ (8 * j) Δ)
    (arity : 9 * j ≤ w) (len : u.length = j) (pos : 0 < j) (P : C → Prop) [DecidablePred P]
    (inside : 2 * j ≤ #{a ∈ Δ | P (χ (a :: u))}) (outside : 2 * j ≤ #{a ∈ Δ | ¬P (χ (a :: u))})
    (room : 4 * j * q ≤ #Δ) : q ^ 2 ≤ Fintype.card V := by
  classical
  let f := contrast (ι := Fin (2 * j)) χ fun c => if P c then 1 else 0
  -- An inner product involves at most `8j` points, which may be moved freely.
  have move (π : Perm V) (x y) (hx : ∀ i, x i ∈ Δ ∧ π (x i) ∈ Δ) (hy : ∀ i, y i ∈ Δ ∧ π (y i) ∈ Δ) :
      ∑ v ∈ tuples V j, f (π ∘ x) v * f (π ∘ y) v = ∑ v ∈ tuples V j, f x v * f y v := by
    have few (x : Fin (2 * j) × Bool → V) : #(univ.image x) ≤ 2 * j * 2 := card_image_le.trans (by simp)
    refine hΔ.sum_eq hχ (by omega) π (univ.image x ∪ univ.image y)
      ((card_union_le ..).trans (by have := few x; have := few y; omega)) ?_ fun z z' _ _ same => ?_
    · simp only [mem_union, mem_image]
      rintro _ (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
      exacts [hx i, hy i]
    · have ex (i) : χ (π (x i) :: z) = χ (x i :: z') :=
        same [x i] (List.forall_mem_singleton.2 (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))) (by lengths)
      have ey (i) : χ (π (y i) :: z) = χ (y i :: z') :=
        same [y i] (List.forall_mem_singleton.2 (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))) (by lengths)
      simp only [f, contrast, Function.comp_apply, ex, ey]
  -- There are `2j` groups of `q` pairs, and `I` chooses one pair from each.
  obtain ⟨E, hE⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (2 * j) × Fin q × Bool) (s := Δ)
    (le_trans (le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring)) room)
  let pairs (I : Fin (2 * j) → Fin q) (p : Fin (2 * j) × Bool) : V := E (p.1, I p.1, p.2)
  have mem (I p) : pairs I p ∈ Δ := hE ⟨_, rfl⟩
  have inj (I) : (pairs I).Injective := fun p p' h =>
    Prod.ext (congrArg (·.1) (E.injective h)) (congrArg (·.2.2) (E.injective h))
  have count := card_le_of_orthogonal (tuples V j) (fun I => f (pairs I)) (fun I J ne => ?_) fun I => ?_
  · rw [card_tuples, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul] at count
    exact (Nat.pow_le_pow_iff_left pos.ne').1 count
  · -- Two different choices are orthogonal: exchange a pair that only one of them uses.
    obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
    let π := swap (pairs I (i, true)) (pairs I (i, false))
    have stays (K p) : pairs K p ∈ Δ ∧ π (pairs K p) ∈ Δ := ⟨mem .., by rw [swap_apply_def]; split_ifs <;> apply mem⟩
    have fixed : π ∘ pairs J = pairs J := funext fun p => by
      apply swap_apply_of_ne_of_ne <;> simp only [pairs, ne_eq, E.injective.eq_iff, Prod.mk.injEq] <;> grind
    have flipped (v) : f (π ∘ pairs I) v = -f (pairs I) v := contrast_swap _ (inj I) i v
    have := move π _ _ (stays I) (stays J)
    simp only [fixed, flipped, neg_mul, sum_neg_distrib] at this
    linarith
  · -- No function is zero: move each pair so that `u` tells its points apart.
    obtain ⟨A, hA⟩ := Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin _).trans_le inside)
    obtain ⟨B, hB⟩ := Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin _).trans_le outside)
    have hA (i) := mem_filter.1 (mem_coe.1 (hA ⟨i, rfl⟩))
    have hB (i) := mem_filter.1 (mem_coe.1 (hB ⟨i, rfl⟩))
    have apart (i i') : A i ≠ B i' := fun h => (hB i').2 (h ▸ (hA i).2)
    obtain ⟨π, hπ⟩ := Perm.exists_extending_pair (pairs I) (fun p => if p.2 then A p.1 else B p.1) (inj I) <| by
      rintro ⟨i, _ | _⟩ ⟨i', _ | _⟩ <;> simp [apart, (apart _ _).symm]
    have stays (p) : pairs I p ∈ Δ ∧ π (pairs I p) ∈ Δ := ⟨mem .., by rw [hπ]; split_ifs; exacts [(hA _).1, (hB _).1]⟩
    have one : f (π ∘ pairs I) u = 1 := prod_eq_one fun i _ => by simp [hπ, (hA i).2, (hB i).2]
    rw [← move π _ _ stays stays]
    exact (sum_pos' (fun _ _ => mul_self_nonneg _) ⟨u, mem_tuples.2 len, by simp [one]⟩).ne'

end GraphIsomorphism
