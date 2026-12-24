import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! # Sets of positions on which the key is balanced

Projecting a predicate to a parity needs exactly uniform bits on its other inputs, and a key is seldom exactly balanced.
But most keys have equally many zeros and ones on some member of a small family of dense sets of positions (`balSt`).
Each set consists of one block of positions and a prefix of a block, and a discrete intermediate value argument finds a
balanced one.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- A discrete intermediate value theorem. Let a never fall, and let b rise by at most 1 in a step. If b starts at or
below a and ends at or above it, then the two meet. -/
theorem exists_eq_of_sequences_cross (a b : ℕ → ℕ) (ha : ∀ t, a t ≤ a (t + 1)) (hb : ∀ t, b (t + 1) ≤ b t + 1)
    (h0 : b 0 ≤ a 0) : ∀ W, a W ≤ b W → ∃ t ≤ W, a t = b t
  | 0, h => ⟨0, le_rfl, by omega⟩
  | W + 1, h => by
    by_cases c : a W ≤ b W
    · obtain ⟨t, l, e⟩ := exists_eq_of_sequences_cross a b ha hb h0 W c
      exact ⟨t, by omega, e⟩
    · have := ha W
      have := hb W
      exact ⟨W + 1, le_rfl, by omega⟩

section
variable {A : Type} [Fintype A] {W : ℕ}

/-- The set of positions that consists of block p and the first t positions of block q. -/
def baH (p q : A) (t : ℕ) (v : A × Fin W) : Prop := v.1 = p ∨ (v.1 = q ∧ v.2.1 < t)

/-- The number of positions in the set `baH` p q t at which the key y has the value c. -/
def countOnSet (y : A → Fin W → F2) (c : F2) (p q : A) (t : ℕ) : ℕ := #{v : A × Fin W | baH p q t v ∧ y v.1 v.2 = c}

theorem countOnSet_le_succ (y : A → Fin W → F2) (c : F2) (p q : A) (t : ℕ) :
    countOnSet y c p q t ≤ countOnSet y c p q (t + 1) :=
  card_le_card fun v h => by
    rw [mem_filter] at h ⊢
    exact ⟨h.1, h.2.1.imp id fun g => ⟨g.1, Nat.lt_succ_of_lt g.2⟩, h.2.2⟩

/-- A longer prefix has one more position, so each count rises by at most 1. -/
theorem countOnSet_succ_le (y : A → Fin W → F2) (c : F2) (p q : A) (t : ℕ) :
    countOnSet y c p q (t + 1) ≤ countOnSet y c p q t + 1 := by
  by_cases l : t < W
  · refine le_trans (card_le_card fun v h => ?_) (card_insert_le (q, ⟨t, l⟩) _)
    rw [mem_filter] at h
    rw [mem_insert, mem_filter]
    rcases h.2.1 with g | g
    · exact .inr ⟨h.1, .inl g, h.2.2⟩
    · by_cases e : v.2.1 = t
      · exact .inl (Prod.ext g.1 (Fin.ext e))
      · exact .inr ⟨h.1, .inr ⟨g.1, by have := g.2; omega⟩, h.2.2⟩
  · refine le_trans (card_le_card fun v h => ?_) (Nat.le_succ _)
    rw [mem_filter] at h ⊢
    exact ⟨h.1, h.2.1.imp id fun g => ⟨g.1, by have := v.2.2; omega⟩, h.2.2⟩

/-- For t = W the set is the union of the two blocks, so their order does not matter. -/
theorem countOnSet_swap_le (y : A → Fin W → F2) (c : F2) (p q : A) : countOnSet y c p q W ≤ countOnSet y c q p W :=
  card_le_card fun v h => by
    rw [mem_filter] at h ⊢
    exact ⟨h.1, h.2.1.elim (fun g => .inr ⟨g, v.2.2⟩) fun g => .inl g.1, h.2.2⟩

/-- For t = 0 the set is block p. -/
theorem countOnSet_zero (y : A → Fin W → F2) (c : F2) (p q : A) : countOnSet y c p q 0 = #{i | y p i = c} := by
  have inj : Function.Injective fun i : Fin W => (p, i) := fun i j h => congrArg Prod.snd h
  rw [← card_image_of_injective _ inj]
  refine congrArg card (Finset.ext fun v => ?_)
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨_, g | g, h⟩
    · exact ⟨v.2, mem_filter.2 ⟨mem_univ _, g ▸ h⟩, Prod.ext g.symm rfl⟩
    · exact absurd g.2 (Nat.not_lt_zero _)
  · rintro ⟨i, h, rfl⟩
    exact ⟨mem_univ _, .inl rfl, (mem_filter.1 h).2⟩

/-- If block p has at least as many zeros as ones, and block q at least as many ones as zeros, then the key is balanced
on one of the sets `baH`. -/
theorem ba_find (y : A → Fin W → F2) (p q : A) (hp : ¬#{i | y p i = 0} < #{i | y p i = 1})
    (hq : ¬#{i | y q i = 1} < #{i | y q i = 0}) :
    ∃ p q, ∃ t ≤ W, countOnSet y 0 p q t = countOnSet y 1 p q t := by
  by_cases c : countOnSet y 0 p q W ≤ countOnSet y 1 p q W
  · exact ⟨p, q, exists_eq_of_sequences_cross _ _ (countOnSet_le_succ y 0 p q) (countOnSet_succ_le y 1 p q)
      (by rw [countOnSet_zero, countOnSet_zero]; omega) W c⟩
  · have a := countOnSet_swap_le y 0 p q
    have b := countOnSet_swap_le y 1 q p
    obtain ⟨t, l, e⟩ := exists_eq_of_sequences_cross _ _ (countOnSet_le_succ y 1 q p) (countOnSet_succ_le y 0 q p)
      (by rw [countOnSet_zero, countOnSet_zero]; omega) W (by omega)
    exact ⟨q, p, t, l, e.symm⟩

end

/-- By symmetry, each bit value has a strict majority in a uniform block with probability at most 1/2. -/
theorem ba_half (W : ℕ) :
    ((unif (Fin W → F2)).pr fun w => #{i | w i = 0} < #{i | w i = 1}) ≤ 1 / 2 ∧
    ((unif (Fin W → F2)).pr fun w => #{i | w i = 1} < #{i | w i = 0}) ≤ 1 / 2 := by
  have e : ((unif (Fin W → F2)).pr fun w => #{i | w i = 0} < #{i | w i = 1}) =
      (unif (Fin W → F2)).pr fun w => #{i | w i = 1} < #{i | w i = 0} := by
    refine (congrArg (·.pr fun w => #{i | w i = 0} < #{i | w i = 1})
      (law_add_right (Ω := Fin W → F2) fun _ => 1)).symm.trans ?_
    rw [pr_law]
    refine congrArg _ (funext fun w => ?_)
    have n0 (v : F2) : v + 1 = 0 ↔ v = 1 := by rcases F2.eq_zero_or_one v with rfl | rfl <;> decide
    have n1 (v : F2) : v + 1 = 1 ↔ v = 0 := by rcases F2.eq_zero_or_one v with rfl | rfl <;> decide
    exact congrArg₂ (· < ·) (congrArg card (filter_congr fun i _ => n0 (w i)))
      (congrArg card (filter_congr fun i _ => n1 (w i)))
  have a := Law.pr_not (unif (Fin W → F2)) fun w => #{i | w i = 1} < #{i | w i = 0}
  have b := Law.pr_mono (unif (Fin W → F2)) (E := fun w => #{i | w i = 0} < #{i | w i = 1})
      (E' := fun w => ¬#{i | w i = 1} < #{i | w i = 0}) fun w h => by omega
  constructor <;> linarith

/-- Divide the positions into 2^j blocks. By `ba_find`, a key is balanced on one of the sets unless the same bit value
has a strict majority in all of its blocks. -/
theorem balSt : BalancedSetsExist := fun u j ju => by
  have cj : Fintype.card (V j) = 2 ^ j := by simp
  have cu : Fintype.card (V u) = 2 ^ u := by simp
  -- Divide the positions into 2^j blocks of W positions.
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (u - j) := ⟨_, rfl⟩
  haveI : Nonempty (Fin W) := ⟨⟨0, hW ▸ Nat.two_pow_pos _⟩⟩
  have E : V u ≃ V j × Fin W := Fintype.equivOfCardEq
    (by rw [Fintype.card_prod, cj, cu, Fintype.card_fin, hW, ← pow_add]; exact congrArg _ (by omega))
  have tr (G : V j × Fin W → Prop) : ((unif (V u)).pr fun v => G (E v)) = (unif (V j × Fin W)).pr G :=
    congrArg (·.pr G) (law_bijective E.bijective)
  refine ⟨V j × V j × Fin (W + 1), inferInstance, fun i v => baH i.1 i.2.1 i.2.2.1 (E v), ?_, fun i => ?_, ?_⟩
  -- A set is given by two blocks and the length of a prefix, so there are few sets.
  · rw [Fintype.card_prod, Fintype.card_prod, cj, Fintype.card_fin]
    have w : W + 1 ≤ 2 ^ (u + 1) := by
      have := Nat.pow_le_pow_right two_pos (show u - j ≤ u by omega)
      have := Nat.two_pow_pos u
      rw [pow_succ]; omega
    exact raise_exponent _
      (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos ju) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos ju) w))
  -- Each set contains a whole block, so it is dense.
  · refine le_trans ?_ (tr _).ge
    refine le_trans ?_ (Law.pr_mono _ (E := fun v => v.1 = i.1) fun v h => .inl h)
    refine le_trans (le_of_eq ?_) (pr_unif_fst (Ξ := Fin W) (· = i.1)).ge
    rw [pr_unif_eq, cj]; push_cast; rfl
  -- The blocks of a uniform key are uniform and independent.
  · let F : (V j → Fin W → F2) ≃ Key u := ⟨fun y v => y (E v).1 (E v).2, fun x p i => x (E.symm (p, i)),
      fun y => funext fun p => funext fun i => congrArg (fun v : V j × Fin W => y v.1 v.2) (E.apply_symm_apply (p, i)),
      fun x => funext fun v => congrArg x (E.symm_apply_apply v)⟩
    rw [← law_bijective F.bijective, pr_law]
    -- So each bit value has a strict majority in all of them with probability at most 2^(-2^j).
    have a0 := pr_unif_forall (ι := V j) fun w : Fin W → F2 => #{i | w i = 0} < #{i | w i = 1}
    have a1 := pr_unif_forall (ι := V j) fun w : Fin W → F2 => #{i | w i = 1} < #{i | w i = 0}
    rw [cj] at a0 a1
    have b0 := pow_le_pow_left₀ (Law.pr_nonneg _ _) (ba_half W).1 (2 ^ j)
    have b1 := pow_le_pow_left₀ (Law.pr_nonneg _ _) (ba_half W).2 (2 ^ j)
    rw [one_div_pow] at b0 b1
    have o := Law.pr_or_le (unif (V j → Fin W → F2)) (fun y => ∀ p, #{i | y p i = 0} < #{i | y p i = 1})
      fun y => ∀ p, #{i | y p i = 1} < #{i | y p i = 0}
    have t : (2 : ℝ) / 2 ^ 2 ^ j = 1 / 2 ^ 2 ^ j + 1 / 2 ^ 2 ^ j := by generalize (2 : ℝ) ^ 2 ^ j = Z; ring
    rw [t]
    refine le_trans (Law.pr_mono _ fun y h => ?_) (o.trans (add_le_add (a0.le.trans b0) (a1.le.trans b1)))
    -- Any other key has two blocks that lean in opposite directions, and so it has a balanced set.
    by_contra no
    obtain ⟨p, hp⟩ := not_forall.1 fun g => no (.inl g)
    obtain ⟨q, hq⟩ := not_forall.1 fun g => no (.inr g)
    obtain ⟨p, q, t, l, e⟩ := ba_find y p q hp hq
    refine h ⟨(p, q, ⟨t, by omega⟩), ?_⟩
    refine (tr fun v => baH p q t v ∧ y v.1 v.2 = 0).trans (Eq.trans ?_ (tr fun v => baH p q t v ∧ y v.1 v.2 = 1).symm)
    rw [pr_unif, pr_unif]
    exact congrArg (fun n : ℕ => (n : ℝ) / _) e

end NoisyPredicate
