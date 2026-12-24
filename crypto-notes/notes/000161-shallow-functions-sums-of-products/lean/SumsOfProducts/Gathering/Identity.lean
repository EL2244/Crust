import SumsOfProducts.Referee.Decoder

/-!
# From the short products to the long one (Lemma 10.1)

There is a bit `z p` for each set `p` of coordinates, and a shift adds to it the product of the bits `α i` with `i ∈ p`.
The shift changes the function `z ∅ * ∏ i, α i` by the long product `∏ i, α i`. We want a function that changes in the
same way but involves only small sets. Adding a function that the shift leaves alone does no harm, and the decoder of
Lemma 7.4 supplies one that lowers the degree in `α` by much more than it enlarges the sets `p`.
-/

noncomputable section

namespace SumsOfProducts.Gathering

open Finset Submodule

variable {κ : ℕ}

theorem prod_bits_union (α : Fin κ → 𝔽₂) (A B : Finset (Fin κ)) :
    ∏ i ∈ A ∪ B, α i = (∏ i ∈ A, α i) * ∏ i ∈ B, α i := by
  rw [← prod_union_inter, ← prod_sdiff (inter_subset_left.trans subset_union_left : A ∩ B ⊆ A ∪ B), mul_assoc,
    bit_mul_self]

theorem prod_bits_biUnion {μ : ℕ} (α : Fin κ → 𝔽₂) (A : Finset (Fin μ)) (B : Fin μ → Finset (Fin κ)) :
    ∏ i ∈ A.biUnion B, α i = ∏ k ∈ A, ∏ i ∈ B k, α i := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert k A hk ih => rw [biUnion_insert, prod_bits_union, ih, prod_insert hk]

/-- A monomial of large degree has `μ` factors of degree `s`. -/
theorem exists_factors (J : Finset (Fin κ)) {μ s : ℕ} (large : μ * s ≤ #J) :
    ∃ (J₀ : Finset (Fin κ)) (B : Fin μ → Finset (Fin κ)), #J₀ + μ * s = #J ∧ (∀ k, #(B k) = s) ∧
      ∀ α : Fin κ → 𝔽₂, ∏ i ∈ J, α i = (∏ i ∈ J₀, α i) * ∏ k, ∏ i ∈ B k, α i := by
  induction μ with
  | zero => exact ⟨J, Fin.elim0, by simp, fun k => k.elim0, by simp⟩
  | succ μ ih =>
    rw [Nat.succ_mul] at large
    obtain ⟨J₀, B, total, size, factors⟩ := ih (by omega)
    obtain ⟨B', inside, size'⟩ := exists_subset_card_eq (s := J₀) (n := s) (by omega)
    refine ⟨J₀ \ B', Fin.cons B' B, ?_, Fin.cases (by simpa using size') (by simpa using size), fun α => ?_⟩
    · have := card_sdiff_add_card_eq_card inside
      rw [Nat.succ_mul]
      omega
    · rw [factors, ← prod_sdiff inside, Fin.prod_univ_succ, mul_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ]

/-- The pairs `(z, α)`. -/
abbrev Pair (κ : ℕ) := (Finset (Fin κ) → 𝔽₂) × (Fin κ → 𝔽₂)

def shift (ω : Pair κ) : Pair κ := (fun p => ω.1 p + ∏ i ∈ p, ω.2 i, ω.2)

/-- The functions that the shift leaves alone. -/
def invariant (κ : ℕ) : Space (Pair κ) := (LinearMap.funLeft 𝔽₂ 𝔽₂ shift).fixedSubmodule

/-- A monomial in `α`, times a function of some bits of `z`. -/
def term {ι : Type} (J : Finset (Fin κ)) (φ : BoolFun ι) (p : ι → Finset (Fin κ)) (ω : Pair κ) : 𝔽₂ :=
  (∏ i ∈ J, ω.2 i) * φ fun i => ω.1 (p i)

/-- The span of the terms of degree `n` in `α` that read `d` bits of `z`, for sets of at most `r` elements. -/
def terms (κ d r n : ℕ) : Space (Pair κ) :=
  span 𝔽₂ {f | ∃ (ι : Type) (_ : Fintype ι) (J : Finset (Fin κ)) (φ : BoolFun ι) (p : ι → Finset (Fin κ)),
    Fintype.card ι ≤ d ∧ (∀ i, #(p i) ≤ r) ∧ #J ≤ n ∧ term J φ p = f}

/-- Step 1. Up to an invariant function, the degree falls by `d s` while the sets grow by `s`. -/
theorem terms_le {d r r' s n : ℕ} (large : 16 * d * s ≤ n) (hr : r + s ≤ r') :
    terms κ d r (n + d * s) ≤ terms κ (d + 16 * d * d) r' n ⊔ invariant κ := by
  refine span_le.2 ?_
  rintro _ ⟨ι, _, J, φ, p, few, small, degree, rfl⟩
  by_cases low : #J ≤ n
  · exact mem_sup_left <|
      subset_span ⟨ι, inferInstance, J, φ, p, by omega, fun i => (small i).trans (by omega), low, rfl⟩
  obtain ⟨J₀, B, total, size, factors⟩ := exists_factors J (μ := 16 * d) (s := s) (by omega)
  obtain ⟨G, far⟩ := exists_linear_code ι (Fin (16 * d)) d (by rw [Fintype.card_fin]; omega)
  obtain ⟨Θ, ψ, decodes⟩ := decoder_identity φ (fun x k => ∑ i, G i k * x i) far
  -- The decoder is run on invariant bits, which are a codeword with errors.
  let decoded (ω : Pair κ) : 𝔽₂ := (∏ i ∈ J₀, ω.2 i) * Θ (fun k => ∏ i ∈ B k, ω.2 i)
    fun k => (∏ i ∈ B k, ω.2 i) * (∑ i, G i k * ω.1 (p i)) + ∑ i, G i k * ω.1 (p i ∪ B k)
  have decoded_mem : decoded ∈ invariant κ := funext fun ω => by
    refine congrArg (fun v => (∏ i ∈ J₀, ω.2 i) * Θ (fun k => ∏ i ∈ B k, ω.2 i) v) (funext fun k => ?_)
    simp only [shift, mul_sum, ← sum_add_distrib, prod_bits_union]
    exact sum_congr rfl fun i _ => by
      linear_combination CharTwo.add_self_eq_zero (G i k * (∏ i ∈ p i, ω.2 i) * ∏ i ∈ B k, ω.2 i)
  -- It leaves one term for each set `A` of more than `d` errors.
  let leftover (A : Finset (Fin (16 * d))) := term (J₀ ∪ Aᶜ.biUnion B)
    (fun x : ι ⊕ Fin (16 * d) × ι → 𝔽₂ => ψ A (fun i => x (.inl i)) * ∏ k ∈ A, ∑ i, G i k * x (.inr (k, i)))
    (Sum.elim p fun x => p x.2 ∪ B x.1)
  have leftover_mem (A) (many : d < #A) : leftover A ∈ terms κ (d + 16 * d * d) r' n := by
    refine subset_span ⟨_, inferInstance, _, _, _, ?_, ?_, ?_, rfl⟩
    · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact Nat.add_le_add few (Nat.mul_le_mul_left _ few)
    · rintro (i | ⟨k, i⟩)
      · exact (small i).trans (by omega)
      · exact (card_union_le _ _).trans ((Nat.add_le_add (small i) (size k).le).trans hr)
    · have kept := card_biUnion_le_card_mul Aᶜ B s fun k _ => (size k).le
      have all : #A * s + #Aᶜ * s = 16 * d * s := by rw [← add_mul, card_add_card_compl, Fintype.card_fin]
      have lost := Nat.mul_le_mul_right s many.le
      exact (card_union_le _ _).trans (by omega)
  have split : term J φ p = decoded - ∑ A with d < #A, leftover A := funext fun ω => by
    have := decodes (fun i => ω.1 (p i)) (fun k => ∏ i ∈ B k, ω.2 i) fun k => ∑ i, G i k * ω.1 (p i ∪ B k)
    rw [Pi.sub_apply, Finset.sum_apply, eq_sub_iff_add_eq]
    refine Eq.trans ?_ (congrArg ((∏ i ∈ J₀, ω.2 i) * ·) this.symm)
    simp only [leftover, term, factors, prod_bits_union, prod_bits_biUnion, Sum.elim_inl, Sum.elim_inr]
    rw [mul_add, mul_sum]
    exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun A _ => by ring)
  rw [split]
  exact sub_mem (mem_sup_right decoded_mem) (mem_sup_left (sum_mem fun A hA => leftover_mem A (mem_filter.1 hA).2))

/-- The number of bits of `z` that a term reads after `k` steps. -/
def bitsRead (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => bitsRead a k + 16 * bitsRead a k * bitsRead a k

theorem le_bitsRead (a k : ℕ) : a ≤ bitsRead a k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Nat.le_add_right _ _)

theorem bitsRead_dvd {a k N : ℕ} (h : k ≤ N) : bitsRead a k ∣ bitsRead a N := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => exact dvd_add ih (ih.mul_left _)

/-- Step 2. After `16 a` steps, both the degree and the sets are at most `κ / a`. -/
theorem exists_small_terms {a : ℕ} (ha : 0 < a) : ∃ κ d r, 0 < κ ∧ a * r ≤ κ ∧
    (fun ω : Pair κ => (∏ i, ω.2 i) * ω.1 ∅) ∈ terms κ d r r ⊔ invariant κ := by
  obtain ⟨E, hE⟩ : ∃ E, bitsRead a (16 * a) = E := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : a ∣ E := hE ▸ bitsRead_dvd (Nat.zero_le _)
  have E_pos : 0 < E := hE ▸ ha.trans_le (le_bitsRead a _)
  have after (k : ℕ) : ∀ left, k + left = 16 * a → (fun ω : Pair (16 * a * E) => (∏ i, ω.2 i) * ω.1 ∅) ∈
      terms _ (bitsRead a k) (k * s₀) (16 * E + left * E) ⊔ invariant _ := by
    induction k with
    | zero =>
      intro left all
      obtain rfl : left = 16 * a := by omega
      exact mem_sup_left (subset_span ⟨Unit, inferInstance, univ, fun x => x (), fun _ => ∅,
        Fintype.card_unit.trans_le ha, by simp, by simp, rfl⟩)
    | succ k ih =>
      intro left all
      obtain ⟨s, hs⟩ : bitsRead a k ∣ E := hE ▸ bitsRead_dvd (by omega)
      have s_le : s ≤ s₀ :=
        Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right s (le_bitsRead a k)).trans_eq (hs.symm.trans hs₀)) ha
      have before := ih (left + 1) (by omega)
      rw [show 16 * E + (left + 1) * E = 16 * E + left * E + bitsRead a k * s by rw [← hs]; ring] at before
      exact sup_le (terms_le (by rw [mul_assoc, ← hs]; omega) (by rw [Nat.succ_mul]; omega)) le_sup_right before
  refine ⟨16 * a * E, bitsRead a (16 * a), 16 * E, by positivity, le_of_eq (by ring), ?_⟩
  have last := after (16 * a) 0 rfl
  rwa [zero_mul, add_zero, mul_assoc 16 a s₀, ← hs₀] at last

/-- The sets of at most `κ / a` coordinates. -/
abbrev SmallSet (κ a : ℕ) := {p : Finset (Fin κ) // a * #p ≤ κ}

theorem exists_coefficients_of_mem_terms {a d r : ℕ} {f : Pair κ → 𝔽₂} (hr : a * r ≤ κ) (hf : f ∈ terms κ d r r) :
    ∃ G : SmallSet κ a → BoolFun (SmallSet κ a), ∀ ω, f ω = ∑ J, G J (fun p => ω.1 p) * ∏ i ∈ J.1, ω.2 i := by
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨ι, _, J, φ, p, -, small, degree, rfl⟩ := hf
    let asSmall (p : Finset (Fin κ)) (h : #p ≤ r) : SmallSet κ a := ⟨p, (Nat.mul_le_mul_left a h).trans hr⟩
    refine ⟨fun J' z => if J' = asSmall J degree then φ fun i => z (asSmall (p i) (small i)) else 0, fun ω => ?_⟩
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact mul_comm _ _
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨G, hG⟩ := hf
    obtain ⟨G', hG'⟩ := hg
    exact ⟨G + G', fun ω => by simp only [Pi.add_apply, hG, hG', add_mul, sum_add_distrib]⟩
  | smul c f _ hf =>
    obtain ⟨G, hG⟩ := hf
    exact ⟨c • G, fun ω => by simp only [Pi.smul_apply, smul_eq_mul, hG, mul_sum, mul_assoc]⟩

/-- **Lemma 10.1.** The function `G(z, α)` has degree at most `κ / a` in `α`, so it is given by one coefficient `G J z`
for each small set `J`. -/
theorem exists_shift_identity {a : ℕ} (ha : 0 < a) : ∃ (κ : ℕ) (G : SmallSet κ a → BoolFun (SmallSet κ a)), 0 < κ ∧
    ∀ (σ : 𝔽₂) (z : SmallSet κ a → 𝔽₂) (α : Fin κ → 𝔽₂),
      ∑ J, G J (fun p => z p + σ * ∏ i ∈ p.1, α i) * ∏ i ∈ J.1, α i + ∑ J, G J z * ∏ i ∈ J.1, α i = σ * ∏ i, α i := by
  obtain ⟨κ, d, r, κ_pos, hr, mem⟩ := exists_small_terms ha
  obtain ⟨f, small, g, unchanged, sum⟩ := mem_sup.1 mem
  obtain ⟨G, coefficients⟩ := exists_coefficients_of_mem_terms hr small
  refine ⟨κ, G, κ_pos, fun σ z α => ?_⟩
  obtain rfl | rfl := bit_cases σ
  · simp only [zero_mul, add_zero, CharTwo.add_self_eq_zero]
  obtain ⟨z, rfl⟩ : ∃ z' : Finset (Fin κ) → 𝔽₂, (fun p : SmallSet κ a => z' p) = z :=
    ⟨fun p => if h : a * #p ≤ κ then z ⟨p, h⟩ else 0, funext fun p => dite_eq_left p.2⟩
  have here := congrFun sum (z, α)
  have there := congrFun sum (shift (z, α))
  rw [Pi.add_apply, show g (shift (z, α)) = g (z, α) from congrFun unchanged _] at there
  simp only [Pi.add_apply, coefficients, shift, prod_empty] at here there
  simp only [one_mul]
  linear_combination here + there + CharTwo.add_self_eq_zero ((∏ i, α i) * z ∅ - g (z, α))

end SumsOfProducts.Gathering
