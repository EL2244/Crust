import PolynomialFactoring.Rank.Rank

/-!
# Few means one (Lemma 10.7(a))

If a type had few elements but more than one, the codes of one element would form a block of small index among the codes
of all, and the algorithm could recurse.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] {M : Coloring Ω} {a : A} {b : B}

@[invariant] theorem invariant_codes [M.Short 10 A] :
    M.Invariant () fun p : (Fin (len Ω A) → Ω) × A => Codes p.1 p.2 := by
  refine .of_imp fun (u, a) (u', a') same h => ?_
  obtain ⟨z, hz, same⟩ := Same.decode (show M.Same (a, u) (a', u') by rearrange same) h
  exact Same.eq (M := M) (a := a) (a' := z) (c' := a') (by rearrange same) ▸ hz

theorem isBlocks_codes [M.Short 20 A] [M.Short 20 B] {f : A → B} (hf : M.InvariantMap () f) :
    M.Rel.IsBlocks fun u v : Fin (len Ω A) → Ω => ∃ p q : A, Codes u p ∧ Codes v q ∧ f p = f q where
  symm := fun ⟨p, q, hp, hq, e⟩ => ⟨q, p, hq, hp, e.symm⟩
  trans := fun ⟨p, _, hp, hq, e⟩ ⟨_, r, hq', hr, e'⟩ => ⟨p, r, hp, hr, e.trans (Coding.unique hq' hq ▸ e')⟩
  invariant r := by
    have : M.Invariant () fun x : (Fin (len Ω A) → Ω) × (Fin (len Ω A) → Ω) =>
      ∃ p q : A, Codes x.1 p ∧ Codes x.2 q ∧ f p = f q := by invariant
    exact (this.eq_of_same (same_tuples.2 r)).mp

theorem pointSlack_le (M : Coloring Ω) : pointSlack Ω ≤ slack Ω :=
  (Real.rpow_le_rpow_of_exponent_le M.one_lt_slack.le
    (inv_le_one_of_one_le₀ (by exact_mod_cast shortLength_pos))).trans_eq (Real.rpow_one _)

variable [M.Short 60 A] [M.Short 60 B]

/-- An object of rank zero is definable. -/
theorem determines_of_rk_eq_zero (h : M.rk a b = 0) : M.Determines b a := by
  refine ⟨fun a' same => by_contra fun ne => ?_⟩
  obtain ⟨u, hu⟩ := exists_code (Ω := Ω) (a, b)
  obtain ⟨v₁, same₁, generic⟩ := M.exists_generic u (a, b) u
  obtain ⟨v₂, same₂⟩ := same.extend u
  have hv₁ : Codes v₁ (a, b) := (invariant_codes.eq_of_same same₁).mp hu
  have hv₂ : Codes v₂ (a', b) :=
    (invariant_codes.eq_of_same (show M.Same (u, a, b) (v₂, a', b) by rearrange same₂)).mp hu
  have index := M.regular.index (u := u) (v₁ := v₁) (v₂ := v₂) (M.len_le (A × B))
    (isBlocks_codes (f := fun p : A × B => p) (by invariant))
    (isBlocks_codes (f := fun p : A × B => p.2) (by invariant))
    (same_tuple.1 (by rearrange same₁.symm)) (same_tuple.1 (by rearrange same₂.symm))
    ⟨_, _, hu, hv₁, rfl⟩ ⟨_, _, hu, hv₁, rfl⟩ ⟨_, _, hu, hv₂, rfl⟩
    fun ⟨p, q, hp, hq, e⟩ => ne (congrArg Prod.fst ((Coding.unique hu hp).trans (Eq.trans e (Coding.unique hq hv₂))))
  have le : M.rk u b ≤ M.rk v₁ u := by
    have : M.rk v₁ ((a, b), u) ≤ M.rk v₁ u := Determines.rk_le (by determined) v₁
    have : M.rank (u, b) ≤ M.rank (u, a, b) := Determines.rank_le (by determined)
    have := M.rk_add_rank u b
    have := M.rk_add_rank u (a, b)
    have := M.rk_add_rank a b
    omega
  have lower : size Ω ^ M.rk u b ≤ slack Ω * #{v | M.Rel.given u v v₁} := by
    refine (pow_le_pow_right₀ M.one_lt_size.le le).trans ?_
    exact ((invariant_tp v₁ u).pow_rk_le (M.self_mem_tp _ _)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2
      (card_le_card fun v h => mem_filter.2 ⟨mem_univ _, same_tuples.1 (by rearrange (mem_tp.1 h).symm)⟩))
      M.slack_pos.le)
  have upper : #{v | M.Rel v u ∧ ∃ p q : A × B, Codes u p ∧ Codes v q ∧ p.2 = q.2} ≤ slack Ω * size Ω ^ M.rk u b := by
    refine card_le_of_rk_le (M := M) (b := b) fun v hv => ?_
    obtain ⟨r, p, q, hp, hq, e⟩ := (mem_filter.1 hv).2
    obtain rfl := Coding.unique hu hp
    obtain ⟨q', same⟩ := (same_tuple.2 r).symm.extend (a, b)
    obtain rfl : q = q' := Coding.unique hq ((invariant_codes.eq_of_same same).mp hu)
    have same : M.Same (u, b) (v, q.2) := by rearrange same
    rw [← e] at same
    exact same.rk_eq.ge
  have K := M.slack_pos
  have n := M.size_pos
  have : size Ω * size Ω ^ M.rk u b ≤ slack Ω ^ 3 * size Ω ^ M.rk u b :=
    calc _ ≤ size Ω * (slack Ω * #{v | M.Rel.given u v v₁}) := by gcongr
      _ = slack Ω * (size Ω * #{v | M.Rel.given u v v₁}) := by ring
      _ ≤ slack Ω * (slack Ω * (slack Ω * size Ω ^ M.rk u b)) := mul_le_mul_of_nonneg_left
        (index.trans (mul_le_mul M.pointSlack_le (by convert upper) (Nat.cast_nonneg _) K.le)) K.le
      _ = _ := by ring
  exact (M.slack_pow_lt_size 3).not_ge (le_of_mul_le_mul_right this (pow_pos n _))

/-- Every element of an invariant set with few elements is definable. -/
theorem Invariant.determines {S : Finset A} (hS : M.Invariant b (· ∈ S)) (ha : a ∈ S) (few : slack Ω * #S < size Ω) :
    M.Determines b a := determines_of_rk_eq_zero (Nat.le_zero.1 (hS.rk_le ha (by simpa using few)))

end PolynomialFactoring.Coloring
