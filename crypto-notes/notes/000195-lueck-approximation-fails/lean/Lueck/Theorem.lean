import Lueck.FewSolutions
import Lueck.ManySolutions
import Lueck.Nullity.Monotone
import Lueck.Nullity.Scalars

/-!
# Proof of Theorem 1.2

Three kinds of chain in `H` give three kinds of limit for the matrix `M` over `F[H]`. We then pass from `F` down to the
prime field, and from there up to any field of the same characteristic.
-/

noncomputable section

open Filter Module Topology

namespace Lueck

namespace Setting

variable (S : Setting)

/-- **Lemma 3.2,** in the paper's terms. -/
theorem ν_antitone {N N' : Subgroup S.G} [N.Normal] [N'.Normal] [N'.FiniteIndex] (le : N' ≤ N) (hN : N ≤ S.H)
    (power : ∃ e, N'.relIndex N = S.p ^ e) : S.ν N' ≤ S.ν N := by
  rw [ν_eq hN, ν_eq (le.trans hN)]
  refine normalizedNullity_le (p := S.p) S.M (Subgroup.comap_mono le) ?_
  rwa [Subgroup.subgroupOf, Subgroup.subgroupOf, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self (by simpa using hN)]

/-- The chain `Nₘ`, for `m ≥ 2`. -/
def congruenceChain : ResidualChain S.H := (S.congruenceSubgroups.drop 2).comap S.H.subtype Subtype.val_injective

/-- The chain `Nₘ ∩ Kⱼ`, where `j` may grow with `m`. -/
def unwoundChain (j : ℕ →o ℕ) : ResidualChain S.H :=
  S.congruenceChain.inf (fun n => (S.K (j n)).subgroupOf S.H) fun _ _ h =>
    Subgroup.comap_mono (K_antitone (j.monotone h))

theorem isPChain_congruenceChain : S.congruenceChain.IsPChain S.p := fun n => (hasPowerIndex_N (n + 2)).comap _

theorem isPChain_unwoundChain (j : ℕ →o ℕ) : (S.unwoundChain j).IsPChain S.p :=
  fun n => (S.isPChain_congruenceChain n).inf ((hasPowerIndex_K (j n)).comap _)

/-- Many solutions, by Proposition 5.1. -/
theorem one_le_congruenceChain (n : ℕ) : 1 ≤ normalizedNullity S.M (S.congruenceChain.term n) :=
  (one_le_ν (Nat.le_add_left 2 n)).trans_eq (ν_eq (N_le_H (Nat.le_add_left 2 n)))

/-- Few solutions, by Proposition 4.1. -/
theorem unwoundChain_le (j : ℕ →o ℕ) (n : ℕ) :
    normalizedNullity S.M ((S.unwoundChain j).term n) ≤ (S.q : ℝ) ^ 2 / (S.K (j n)).index :=
  have le : S.N (n + 2) ⊓ S.K (j n) ≤ S.H := inf_le_left.trans (N_le_H (Nat.le_add_left 2 n))
  (ν_eq le).ge.trans (ν_le le inf_le_right)

/-- The solutions at `Nₘ` lift to `Nₘ ∩ Kⱼ`, while the index grows by a factor of at most `[G : Kⱼ]`. -/
theorem le_unwoundChain (j : ℕ →o ℕ) (n : ℕ) :
    1 / ((S.K (j n)).index : ℝ) ≤ normalizedNullity S.M ((S.unwoundChain j).term n) := by
  have many : (S.congruenceChain.term n).index ≤ nullity S.M (S.congruenceChain.term n) :=
    Nat.cast_le.1 ((one_le_div (index_cast_pos _)).1 (S.one_le_congruenceChain n))
  have lift := nullity_mono S.M (S.congruenceChain.term n) (N' := (S.unwoundChain j).term n) inf_le_left
  have index : ((S.unwoundChain j).term n).index ≤ nullity S.M ((S.unwoundChain j).term n) * (S.K (j n)).index :=
    Subgroup.index_inf_le.trans (Nat.mul_le_mul (many.trans lift) Subgroup.relIndex_le_index)
  rw [normalizedNullity, div_le_div_iff₀ (index_cast_pos _) (index_cast_pos _), one_mul]
  exact_mod_cast index

theorem tendsto_bound : Tendsto (fun j => (S.q : ℝ) ^ 2 / (S.K j).index) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_index_K)

/-- Along `Nₘ` the limit is at least 1. -/
theorem large_limit : ∃ L, HasLimit S.M S.congruenceChain L ∧ 1 ≤ L :=
  let ⟨L, h⟩ := S.isPChain_congruenceChain.exists_hasLimit S.M
  ⟨L, h, ge_of_tendsto' h S.one_le_congruenceChain⟩

/-- Along `Nₘ ∩ Kₘ` the limit is 0. -/
theorem zero_limit : HasLimit S.M (S.unwoundChain ⟨(· + 2), fun _ _ h => Nat.add_le_add_right h 2⟩) 0 :=
  squeeze_zero (fun _ => normalizedNullity_nonneg _ _) (S.unwoundChain_le _)
    (S.tendsto_bound.comp (tendsto_add_atTop_nat 2))

/-- Along `Nₘ ∩ Kⱼ`, with `j` fixed, the limit is small but positive. -/
theorem small_limit (j : ℕ) : ∃ L, HasLimit S.M (S.unwoundChain ⟨fun _ => j, monotone_const⟩) L ∧
    1 / ((S.K j).index : ℝ) ≤ L ∧ L ≤ (S.q : ℝ) ^ 2 / (S.K j).index :=
  let ⟨L, h⟩ := (S.isPChain_unwoundChain ⟨fun _ => j, monotone_const⟩).exists_hasLimit S.M
  ⟨L, h, ge_of_tendsto' h (S.le_unwoundChain ⟨fun _ => j, _⟩), le_of_tendsto' h (S.unwoundChain_le ⟨fun _ => j, _⟩)⟩

/-- Every prime has a setting, with `h = p³`. For `p = 2` it is the example of Section 2. -/
def ofPrime (p : ℕ) [hp : Fact p.Prime] : Setting where
  p := p
  h := p ^ 3
  h_eq_pow := ⟨3, rfl⟩
  h_large := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hp.out.two_le 2)) hp.out.pos
  F := GaloisField p 6
  card_F := by rw [GaloisField.fintype_card p 6 (by decide), ← pow_mul]

end Setting

variable {k K Γ Γ' I J I' J' : Type*} [Field k] [Field K] [Group Γ] [Group Γ'] [Fintype J] [Fintype J'] {p : ℕ}

/-- The conclusion of Theorem 1.2, for one matrix. -/
def IsCounterexample (p : ℕ) (M : Matrix I J (MonoidAlgebra k Γ)) : Prop :=
  (∃ c L, HasLimit M c L ∧ c.IsPChain p ∧ 1 ≤ L ∧ ∀ n, 1 ≤ normalizedNullity M (c.term n)) ∧
  (∃ c, HasLimit M c 0 ∧ c.IsPChain p) ∧
  ∀ ε > 0, ∃ c L, HasLimit M c L ∧ c.IsPChain p ∧ 0 < L ∧ L < ε

/-- Theorem 1.2 over the field `F`. -/
theorem Setting.isCounterexample (S : Setting) : IsCounterexample S.p S.M := by
  refine ⟨?_, ⟨_, S.zero_limit, S.isPChain_unwoundChain _⟩, fun ε hε => ?_⟩
  · obtain ⟨L, h, large⟩ := S.large_limit
    exact ⟨_, L, h, S.isPChain_congruenceChain, large, S.one_le_congruenceChain⟩
  · obtain ⟨j, hj⟩ := (S.tendsto_bound.eventually (gt_mem_nhds hε)).exists
    obtain ⟨L, h, lower, upper⟩ := S.small_limit j
    exact ⟨_, L, h, S.isPChain_unwoundChain _, (one_div_pos.2 (index_cast_pos _)).trans_le lower, upper.trans_lt hj⟩

/-- A matrix whose nullities are a fixed multiple of those of a counterexample is a counterexample too. -/
theorem IsCounterexample.of_nullity_eq [Fact p.Prime] {M : Matrix I J (MonoidAlgebra k Γ)} (h : IsCounterexample p M)
    {M' : Matrix I' J' (MonoidAlgebra K Γ')} (e : Γ ≃* Γ') {s : ℕ} (hs : 0 < s)
    (same : ∀ (N : Subgroup Γ') [N.Normal] [N.FiniteIndex], nullity M' N = s * nullity M (N.comap e.toMonoidHom)) :
    IsCounterexample p M' := by
  let move (c : ResidualChain Γ) := c.comap e.symm.toMonoidHom e.symm.injective
  have scale (c n) : normalizedNullity M' ((move c).term n) = s * normalizedNullity M (c.term n) := by
    have back : ((move c).term n).comap e.toMonoidHom = c.term n :=
      Subgroup.ext fun g => by simp [move, ResidualChain.comap]
    rw [normalizedNullity, same, ← Subgroup.index_comap_of_surjective _ (f := e.toMonoidHom) e.surjective]
    simp only [back, Nat.cast_mul, mul_div_assoc, normalizedNullity]
  have limit {c L} (h : HasLimit M c L) : HasLimit M' (move c) (s * L) :=
    (h.const_mul (s : ℝ)).congr fun n => (scale c n).symm
  have powers {c : ResidualChain Γ} (h : c.IsPChain p) : (move c).IsPChain p := fun n => (h n).comap _
  have one_le : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  obtain ⟨⟨c₁, L, h₁, p₁, large, terms⟩, ⟨c₂, h₂, p₂⟩, small⟩ := h
  refine ⟨⟨_, _, limit h₁, powers p₁, one_le_mul_of_one_le_of_one_le one_le large, fun n => ?_⟩,
    ⟨_, mul_zero (s : ℝ) ▸ limit h₂, powers p₂⟩, fun ε hε => ?_⟩
  · exact (one_le_mul_of_one_le_of_one_le one_le (terms n)).trans (scale c₁ n).ge
  · obtain ⟨c₃, L, h₃, p₃, lower, upper⟩ := small (ε / s) (div_pos hε pos)
    exact ⟨_, _, limit h₃, powers p₃, mul_pos pos lower, (lt_div_iff₀' pos).1 upper⟩

/-- **Theorem 1.2.** Write `M` in a basis of `F` over the prime field, and extend the scalars to `k`. -/
theorem Setting.exists_counterexample (S : Setting) (k : Type*) [Field k] [CharP k S.p] :
    ∃ (r a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra k (FreeGroup (Fin r)))), IsCounterexample S.p M := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_freeGroup
  let basis := finBasis (ZMod S.p) S.F
  exact ⟨_, _, _, _, S.isCounterexample.of_nullity_eq e finrank_pos fun N _ _ =>
    (nullity_transport (inCoordinates basis S.M) (ZMod.castHom dvd_rfl k) e
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm N).trans (nullity_inCoordinates basis S.M _)⟩

end Lueck
