import TwoWeak.Shuffle.Spreading
import Shared.Probability.Part

/-!
# The shuffle mixes the whole deck

This file takes the place of Theorem 8.7. A card spreads over a subspace as long as half of the cards there are not watched. So,
card by card, the shuffle mixes half of the deck. The other half is a subspace, and is shuffled beforehand in the same way, much
as in the sometimes-recurse shuffle of Morris and Rogaway. After `n` such stages all cards but one are in nearly uniform
positions, and then so is the last. The directions are chosen at random, and are then fixed by averaging.
-/

noncomputable section
namespace TwoWeak.Shuffle
open Equiv Finset
variable {n : ℕ} {A : Finset (Block n)} {B W : AddSubgroup (Block n)} {x : Block n} {δ : ℝ} {l l₀ : List (Block n)}
  {f : Perm (Block n) → ℝ}

/-- With the directions `l`, the positions of the cards outside `A` are within `δ` of uniform. -/
def MixesOutside (A : Set (Block n)) (δ : ℝ) (l : List (Block n)) : Prop :=
  ∀ f, IsBlindTo A f → (∀ π, f π ∈ Set.Icc 0 1) → (shuffled l).ex f ≤ (unif _).ex f + δ

/-! ## One stage -/

theorem ex_shuffled_append : (shuffled (l ++ l₀)).ex f = (shuffled l).ex fun σ => (shuffled l₀).ex fun τ => f (τ * σ) := by
  induction l generalizing f with
  | nil => simp [shuffled]
  | cons K l ih => simp only [List.cons_append, shuffled, Law.ex_bind, Law.ex_map, ih, mul_assoc]

theorem of_mem_directions {r : ℕ} (hl : l ∈ (directions W r).support) : l.length = r ∧ ∀ K ∈ l, K ∈ W := by
  obtain ⟨K, hK, rfl⟩ := Law.mem_support_map.1 hl
  simpa [Law.mem_support_pi] using hK

/-- Earlier rounds within `W` do no harm to the cards outside `W`. -/
theorem MixesOutside.append (mixes : MixesOutside W δ l₀) (within : ∀ K ∈ l, K ∈ W) : MixesOutside W δ (l ++ l₀) := by
  induction l with
  | nil => exact mixes
  | cons K l ih =>
    obtain ⟨hK, within⟩ := List.forall_mem_cons.1 within
    refine fun f blind range => Law.ex_le_const (unif (Block n → Bool)) fun F => ?_
    rw [← ex_unif_equiv (Equiv.mulRight (swapOrNot K F)) f]
    exact ih within _ (fun π π' agree => blind _ _ fun z out => agree _ ((swapOrNot_mem hK F).not.2 out)) fun _ => range _

/-- A test that watches a random card of `A` sees only which positions the cards of `A` occupy. -/
theorem IsBlindTo.average (blind : IsBlindTo (A \ {x}) f) (nonempty : A.Nonempty) :
    IsBlindTo A fun π => (unifOn A nonempty).ex fun y => f (π * swap x y) := by
  have mem {π π' : Perm (Block n)} (agree : ∀ z ∉ A, π z = π' z) (y) (hy : y ∈ A) : π'.symm (π y) ∈ A := by
    by_contra out
    exact out (by rwa [π.injective ((agree _ out).trans (π'.apply_symm_apply _))])
  intro π π' agree
  simp only [ex_unifOn]
  congr 1
  exact sum_nbij' _ _ (mem agree) (mem fun z out => (agree z out).symm) (by simp) (by simp) fun y hy =>
    blind.relabel hy (mem agree y hy) agree (by simp)

/-- If `W` is the union of `A` and `S`, and `A` is at least half of it, then the cards of `S` may be watched as well. Each costs one
`exchange`. -/
theorem MixesOutside.watch (mixes : MixesOutside W δ l₀) (s : ℕ) {S : Finset (Block n)} (union : ↑(A ∪ S) = (W : Set (Block n)))
    (half : Nat.card W ≤ 2 * A.card) {f : List (Block n) → Perm (Block n) → ℝ} (blind : ∀ l, IsBlindTo A (f l))
    (range : ∀ l π, f l π ∈ Set.Icc 0 1) :
    ((directions W (5 * s)).ex fun l => (shuffled (l ++ l₀)).ex (f l)) ≤
      ((directions W (5 * s)).ex fun l => (unif _).ex (f l)) + (δ + S.card * ((2 ^ n + 1) / 2 ^ s)) := by
  induction S using Finset.induction_on generalizing A f with
  | empty =>
    rw [← A.union_empty, union] at blind
    simpa [Law.ex_add] using Law.ex_mono_support (directions W (5 * s)) fun l hl =>
      mixes.append (of_mem_directions hl).2 (f l) (blind l) (range l)
  | insert x S new ih =>
    rw [union_insert, ← insert_union] at union
    have nonempty := insert_nonempty x A
    replace half : Nat.card W ≤ 2 * (insert x A).card := half.trans (by gcongr; exact subset_insert x A)
    replace blind (l) : IsBlindTo (↑(insert x A) \ {x}) (f l) := fun π π' agree => blind l π π' fun z out => agree z (by simp [out])
    have inside (y) (hy : y ∈ insert x A) : y ∈ W := union.le (mem_union_left S hy)
    have exchanged := exchange half inside nonempty (mem_insert_self x A) s (f := fun l σ => (shuffled l₀).ex fun τ => f l (τ * σ))
      (fun l σ σ' agree => Law.ex_congr _ fun τ => blind l _ _ fun z out => congrArg τ (agree z out))
      fun l σ => ex_mem_Icc _ fun _ => range l _
    have others := ih union half (fun l => (blind l).average nonempty) fun l π => ex_mem_Icc _ fun _ => range l _
    have same (l) : ((unif _).ex fun π => (unifOn _ nonempty).ex fun y => f l (π * swap x y)) = (unif _).ex (f l) := by
      rw [Law.ex_comm]
      exact (Law.ex_congr _ fun y => ex_unif_equiv (Equiv.mulRight (swap x y)) (f l)).trans (Law.ex_const _ _)
    simp only [same, ex_shuffled_append, mul_assoc, Law.ex_comm (shuffled l₀)] at others ⊢
    rw [card_insert_of_notMem new, Nat.cast_succ]
    linarith

/-- One stage: `5 s` earlier rounds, in suitable directions, halve the set of cards that are not mixed. -/
theorem MixesOutside.halve (mixes : MixesOutside W δ l₀) (sub : B ≤ W) (half : Nat.card W ≤ 2 * Nat.card B) (s : ℕ) :
    ∃ l : List (Block n), l.length = 5 * s ∧ MixesOutside B (δ + 2 ^ n * ((2 ^ n + 1) / 2 ^ s)) (l ++ l₀) := by
  classical
  by_contra! fails
  -- Otherwise every list of directions is caught by some test.
  have (l : List (Block n)) : ∃ f, IsBlindTo B f ∧ (∀ π, f π ∈ Set.Icc 0 1) ∧
      (l.length = 5 * s → (unif _).ex f + (δ + 2 ^ n * ((2 ^ n + 1) / 2 ^ s)) < (shuffled (l ++ l₀)).ex f) := by
    by_cases length : l.length = 5 * s
    · simpa only [MixesOutside, not_forall, not_le, exists_prop, length, forall_const] using fails l length
    · exact ⟨fun _ => 0, fun _ _ _ => rfl, fun _ => ⟨le_rfl, zero_le_one⟩, fun h => (length h).elim⟩
  choose f blind range caught using this
  have average := mixes.watch (A := (B : Set (Block n)).toFinset) (S := (W : Set (Block n)).toFinset) s (by simpa using sub)
    (by simpa using half) (by simpa using blind) range
  obtain ⟨l, hl, good⟩ := (directions W (5 * s)).exists_mem_le_ex fun l => (shuffled (l ++ l₀)).ex (f l) - (unif _).ex (f l)
  have few : ((W : Set (Block n)).toFinset.card : ℝ) * ((2 ^ n + 1) / 2 ^ s) ≤ 2 ^ n * ((2 ^ n + 1) / 2 ^ s) :=
    mul_le_mul_of_nonneg_right (card_le_two_pow _) (by positivity)
  rw [Law.ex_sub] at good
  linarith [caught l (of_mem_directions hl).1]

/-! ## All stages -/

/-- The blocks whose bits in `J` are zero. -/
def subcube (J : Finset (Fin n)) : AddSubgroup (Block n) := .pi J fun _ => ⊥

theorem mem_subcube {J : Finset (Fin n)} : x ∈ subcube J ↔ ∀ j ∈ J, x j = false := Iff.rfl

theorem card_subcube_le (j : Fin n) (J : Finset (Fin n)) : Nat.card (subcube J) ≤ 2 * Nat.card (subcube (insert j J)) := by
  have cleared (x : subcube J) : Function.update x.1 j false ∈ subcube (insert j J) := by
    have := mem_subcube.1 x.2
    grind [mem_subcube]
  refine (Nat.card_le_card_of_injective (β := Bool × subcube (insert j J)) (fun x => (x.1 j, ⟨_, cleared x⟩))
    fun x y same => ?_).trans_eq (by simp)
  simpa using congrArg (fun p => Function.update p.2.1 j p.1) same

/-- One stage for each bit in `J` mixes the cards outside the subcube. -/
theorem exists_mixesOutside_subcube (s : ℕ) (J : Finset (Fin n)) : ∃ l : List (Block n),
    l.length = J.card * (5 * s) ∧ MixesOutside (subcube J) (J.card * (2 ^ n * ((2 ^ n + 1) / 2 ^ s))) l := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, fun f blind _ => ?_⟩
    rw [show f = fun _ => f 1 from funext fun π => blind π 1 (by simp [mem_subcube])]
    simp
  | insert j J new ih =>
    obtain ⟨l₀, length₀, mixes⟩ := ih
    obtain ⟨l, length, mixes⟩ := mixes.halve (B := subcube (insert j J))
      (fun x hx => mem_subcube.2 fun i hi => mem_subcube.1 hx i (mem_insert_of_mem hi)) (card_subcube_le j J) s
    rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨l ++ l₀, by rw [List.length_append, length, length₀, add_comm], mixes⟩

/-- The position of the last card is determined by those of the others. -/
theorem isBlindTo_subcube_univ : IsBlindTo (subcube (n := n) univ) f := fun π π' agree => congrArg f <| Equiv.ext fun z => by
  by_contra differ
  have zero {z} (differ : π z ≠ π' z) : z = 0 := funext fun j => mem_subcube.1 (not_imp_comm.1 (agree z) differ) j (mem_univ j)
  have moved : π'.symm (π z) ≠ z := fun e => differ (π'.symm_apply_eq.1 e)
  exact moved ((zero fun e => moved (π.injective (by simpa using e))).trans (zero differ).symm)

theorem law_shuffle : ∀ {R : ℕ} (K : Fin R → Block n), law (shuffle K) = shuffled (List.ofFn K)
  | 0, _ => Law.ext' fun f => by simp [law, shuffle, shuffled]
  | _ + 1, K => by
    rw [law_finCons, List.ofFn_succ, shuffled, ← law_shuffle]
    rfl

/-- The number of rounds that brings the shuffle within `1 / 2 ^ t` of uniform. -/
def rounds (n t : ℕ) : ℕ := n * (5 * (t + 3 * n + 1))

/-- **In place of Theorem 8.7.** With suitable fixed directions and uniform coins, the shuffle is close to a uniform
permutation. -/
theorem exists_mixing_directions (n t : ℕ) : ∃ K : Fin (rounds n t) → Block n, Close (1 / 2 ^ t) (law (shuffle K)) (unif _) := by
  obtain ⟨l, length, mixes⟩ := exists_mixesOutside_subcube (t + 3 * n + 1) (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at length mixes
  have error : (n : ℝ) * (2 ^ n * ((2 ^ n + 1) / 2 ^ (t + 3 * n + 1))) ≤ 1 / 2 ^ t := calc
    _ ≤ (2 ^ n : ℝ) * (2 ^ n * ((2 ^ n + 2 ^ n) / 2 ^ (t + 3 * n + 1))) := by
      gcongr
      exacts [by exact_mod_cast Nat.lt_two_pow_self.le, one_le_pow₀ one_le_two]
    _ = 1 / 2 ^ t := by rw [pow_succ, pow_add, pow_mul']; field_simp; ring
  rw [rounds, ← length]
  refine ⟨l.get, close_of_pr_le fun E => ?_⟩
  classical
  rw [law_shuffle, List.ofFn_get, Law.pr_eq, Law.pr_eq]
  exact (mixes _ isBlindTo_subcube_univ fun π => by split_ifs <;> simp).trans (add_le_add le_rfl error)

/-- The coins may be distinct entries of any table of uniform bits. -/
theorem law_shuffle_of_injective {X : Type} [Finite X] {R : ℕ} (K : Fin R → Block n) {coin : Fin R → Block n → X}
    (distinct : Function.Injective (Function.uncurry coin)) :
    (law fun c : X → Bool => shuffle K fun j z => c (coin j z)) = law (shuffle K) :=
  (law_comp (law_restrict distinct) fun c => shuffle K c.curry).trans (law_equiv (Equiv.curry _ _ _) (shuffle K))

end TwoWeak.Shuffle
