import TriangleKeys.Protocol.Matching
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Birthday
import Shared.Probability.RandomSubsets

/-!
# Sequences of distinct indices

The distribution of a party's sequence does not change when the indices are renamed. Hence each of its entries is uniform,
and so is the place at which it first meets a given sequence. By the birthday bound, it almost certainly does meet it.
-/

noncomputable section
namespace TriangleKeys
open Finset Function

variable {ℓ : ℕ} {alice : Place ℓ → Str ℓ}

theorem le_listLength : √(2 ^ ℓ) * ℓ ≤ listLength ℓ := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right ..))

theorem listLength_le (large : 4 ≤ ℓ) : listLength ℓ ≤ 2 ^ ℓ := by
  have square : ℓ ^ 2 ≤ 2 ^ ℓ := by
    induction ℓ, large using Nat.le_induction with
    | base => rfl
    | succ ℓ large ih => linarith [Nat.mul_le_mul_left ℓ large, pow_succ 2 ℓ]
  have root : (ℓ : ℝ) ≤ √(2 ^ ℓ) := Real.le_sqrt_of_sq_le (by exact_mod_cast square)
  refine max_le Nat.one_le_two_pow (Nat.ceil_le.2 ((mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg _)).trans_eq ?_))
  rw [Real.mul_self_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat]

theorem injective_of_mem_distinctIndices (large : 4 ≤ ℓ) {indices : Place ℓ → Str ℓ}
    (mem : indices ∈ (distinctIndices ℓ).support) : Function.Injective indices := by
  obtain ⟨e⟩ : Nonempty (Place ℓ ↪ Str ℓ) := Embedding.nonempty_of_card_le (by simpa using listLength_le large)
  exact ((Law.mem_support_cond (pr_unif_pos ⟨⇑e, e.injective⟩)).1 mem).2

/-! ## Symmetry -/

theorem distinctIndices_map_perm (σ : Equiv.Perm (Str ℓ)) : (distinctIndices ℓ).map (σ ∘ ·) = distinctIndices ℓ := by
  conv_rhs => rw [distinctIndices, ← law_bijective (σ.bijective.comp_left (α := Place ℓ)), ← unif_map, Law.cond_map]
  simp only [σ.injective.of_comp_iff, distinctIndices]

/-- A random variable is uniform if symmetries of the experiment take each of its values to every other. -/
private theorem uniform_by_symmetry {Ω A : Type} [Finite A] [Nonempty A] {μ : Law Ω} {X : Ω → A}
    (symmetric : ∀ a b, ∃ e : Ω → Ω, μ.map e = μ ∧ ∀ x, X x = a → X (e x) = b) : μ.map X = unif A := by
  have le (a b) : (μ.map X).mass a ≤ (μ.map X).mass b := by
    obtain ⟨e, same, moves⟩ := symmetric a b
    exact (μ.pr_mono moves).trans_eq (congrArg (·.pr (X · = b)) same)
  exact Law.eq_unif_of_mass_eq fun a b => (le a b).antisymm (le b a)

theorem distinctIndices_map_apply (π : Place ℓ) : (distinctIndices ℓ).map (· π) = unif (Str ℓ) :=
  uniform_by_symmetry fun i j => ⟨_, distinctIndices_map_perm (.swap i j), by simp +contextual⟩

open Classical in
/-- The place in Alice's sequence of the first index of Bob's that is also hers. If there is none, a spare place is used. -/
def commonPlace (alice bob : Place ℓ → Str ℓ) (spare : Place ℓ) : Place ℓ :=
  if Meet bob alice then listPlace bob alice else spare

/-- The common place is uniform, whatever Alice's sequence is. -/
theorem map_commonPlace (distinct : Injective alice) :
    (((distinctIndices ℓ).prod (unif (Place ℓ))).map fun p => commonPlace alice p.1 p.2) = unif (Place ℓ) := by
  refine uniform_by_symmetry fun π π' => ?_
  -- Exchange the two places, and Alice's indices at these places.
  let τ := Equiv.swap π π'
  let σ := Equiv.swap (alice π) (alice π')
  have moves (k) : σ (alice k) = alice (τ k) := distinct.swap_apply ..
  have hers (i) : (∃ k, alice k = σ i) ↔ ∃ k, alice k = i := by
    rw [τ.surjective.exists]
    simp only [← moves, σ.injective.eq_iff]
  refine ⟨fun p => (σ ∘ p.1, τ p.2), ?_, fun (bob, spare) common => ?_⟩
  · rw [← Law.map_prod_map _ _ (σ ∘ ·), distinctIndices_map_perm, unif_map, law_bijective τ.bijective]
  suffices commonPlace alice (σ ∘ bob) (τ spare) = τ (commonPlace alice bob spare) from
    this.trans ((congrArg τ common).trans (Equiv.swap_apply_left ..))
  have same : Meet (σ ∘ bob) alice ↔ Meet bob alice := exists_congr fun _ => hers _
  have mine : myPlace (σ ∘ bob) alice = myPlace bob alice := congrArg least (funext fun _ => propext (hers _))
  by_cases meet : Meet bob alice
  · rw [commonPlace, commonPlace, ite_eq_left meet, ite_eq_left (same.2 meet), ← distinct.eq_iff, ← moves, meet.places,
      (same.2 meet).places, mine, comp_apply]
  · rw [commonPlace, commonPlace, ite_eq_right meet, ite_eq_right (mt same.1 meet)]

/-! ## The birthday bound -/

/-- Bob misses all of Alice's indices with probability at most `(1 - m / L) ^ m ≤ exp (-log² L)`. -/
theorem pr_not_meet_le (distinct : Injective alice) : (distinctIndices ℓ).pr (¬Meet · alice) ≤ Real.exp (-ℓ ^ 2) := by
  have card : #(univ.image alice) = listLength ℓ := by simp [card_image_of_injective _ distinct]
  have sets : (univ.powersetCard #(univ.image alice)).Nonempty :=
    ⟨_, mem_powersetCard.2 ⟨subset_univ (univ.image alice), rfl⟩⟩
  have few : (listLength ℓ : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast (by simpa using Fintype.card_le_of_injective _ distinct)
  have many : (ℓ : ℝ) ^ 2 * 2 ^ ℓ ≤ listLength ℓ * listLength ℓ :=
    le_of_eq_of_le (by rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]; ring)
      (mul_self_le_mul_self (by positivity) le_listLength)
  calc (distinctIndices ℓ).pr (¬Meet · alice)
    _ = (unifOn _ sets).pr (Disjoint · (univ.image alice)) := by
      rw [distinctIndices, ← law_perm_comp distinct, ← law_perm_image, pr_law, pr_law]
      exact Law.pr_congr _ (by simp [Meet, disjoint_left])
    _ ≤ (1 - listLength ℓ / 2 ^ ℓ) ^ listLength ℓ := by
      simpa [card, sub_div] using pr_powersetCard_disjoint_le (h := sets) (subset_univ (univ.image alice))
    _ ≤ Real.exp (-(listLength ℓ * (listLength ℓ / 2 ^ ℓ))) :=
      Real.one_sub_pow_le_exp_neg_mul ((div_le_one (by positivity)).2 few) _
    _ ≤ Real.exp (-ℓ ^ 2) := by rwa [Real.exp_le_exp, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ (by positivity)]

end TriangleKeys
