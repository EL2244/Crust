import OneKey.OnePermutation.Start
import OneKey.OnePermutation.Potential
import OneKey.Game.HCoefficient

/-!
# Good keys have a ratio close to one

A walk in the graph of a history is a chain for a word whose letters are `E`, `P` and their inverses, in any order, and
whose links add sums of round keys. So a key with few chains for all these words has a light forest, and the ratio is
close to one.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset HalfEdgeGraph

variable {n r : ℕ} {K : Type}

/-- A letter and a set of round keys for each of `r + 1` positions. -/
abbrev Shape (r : ℕ) := Fin (r + 1) → Letter (Option Unit) × LinkSet r

/-- The word of a shape, for the key schedule `γ`. -/
def wordOf (γ : K → Fin (r + 1) → Block n) (shape : Shape r) : Word (Option Unit) K (Block n) where
  letter t := (shape ⟨t % (r + 1), Nat.mod_lt _ r.succ_pos⟩).1
  link t j := Equiv.addLeft (∑ i ∈ (shape ⟨t % (r + 1), Nat.mod_lt _ r.succ_pos⟩).2.val, γ j i)

/-- The key `j` has distinct inner round keys, and at most `M / base ^ ℓ` chains for each word of length `ℓ ≤ r + 1`. -/
structure Good (γ : K → Fin (r + 1) → Block n) (h : History (Option Unit) (Block n)) (base M : ℝ) (j : K) : Prop where
  distinct : InnerDistinct (γ j)
  few_chains : ∀ shape, ∀ ℓ ≤ r, (wordOf γ shape).chains h j 0 (ℓ + 1) * base ^ (ℓ + 1) ≤ M

theorem isLinkSet_singleton (i : Fin (r + 1)) : IsLinkSet {i} := ⟨singleton_nonempty i, fun h => by simpa using h.1⟩

instance : Nonempty (LinkSet r) := ⟨⟨_, isLinkSet_singleton 0⟩⟩

variable {γ : K → Fin (r + 1) → Block n} {ω : World (Option Unit) (Block n)} {h : History (Option Unit) (Block n)}

/-- A walk is a chain. -/
theorem card_walks_le (pos : 0 < r) (c : Consistent ω h) (j : K) {ℓ : ℕ} (le : ℓ ≤ r) :
    #((graphOf (γ j) c).walks ℓ) ≤ ∑ shape, (wordOf γ shape).chains h j 0 (ℓ + 1) := by
  have chain {ℓ a z} (walk : (graphOf (γ j) c).Walk ℓ a z) : ∃ (port : ℕ → Port n) (S : ℕ → LinkSet r), port 0 = a ∧
      ∀ t ≤ ℓ, ((port t).2, ∑ i ∈ (S t).val, γ j i + (port (t + 1)).2) ∈ table h (port t).1 := by
    induction walk with
    | @single a mem =>
      obtain ⟨S⟩ : Nonempty (LinkSet r) := inferInstance
      refine ⟨fun | 0 => a | _ + 1 => (a.1, ∑ i ∈ S.val, γ j i + ω.perm a.1 a.2), fun _ => S, rfl, fun t ht => ?_⟩
      obtain rfl := Nat.le_zero.1 ht
      simpa only [xor_cancel] using (c.contains a.1).mem_of_mem_inputs (mem_filter.1 mem).2
    | @cons a b ℓ z mem meet onward _ ih =>
      obtain ⟨S₀, links⟩ := exists_linkSet pos meet onward
      obtain ⟨port, S, rfl, rest⟩ := ih
      refine ⟨fun | 0 => a | t + 1 => port t, fun | 0 => S₀ | t + 1 => S t, rfl, ?_⟩
      rintro (_ | t) ht
      · simp only [links]
        exact (c.contains a.1).mem_of_mem_inputs (mem_filter.1 mem).2
      · exact rest t (by omega)
  refine le_trans (card_le_card fun a ha => mem_biUnion.2 ?_) (card_biUnion_le.trans (sum_le_sum fun (shape : Shape r) _ =>
    card_image_le (s := starts ((wordOf γ shape).edges h j) 0 (ℓ + 1)) (f := fun u => ((shape 0).1, u))))
  obtain ⟨z, walk⟩ := mem_walks.1 ha
  obtain ⟨port, S, rfl, known⟩ := chain walk
  refine ⟨fun t => ((port t).1, S t), mem_univ _,
    mem_image.2 ⟨_, mem_starts.2 ⟨fun t => (port t).2, fun t _ ht => ?_, rfl⟩, rfl⟩⟩
  simp only [Word.edges, mem_linked, wordOf, addLeft_symm_apply, Nat.mod_eq_of_lt (show t < r + 1 by omega)]
  exact known t (by omega)

theorem ratio_eq {k : Fin (r + 1) → Block n} (pos : 0 < r) (distinct : InnerDistinct k) :
    ratio (onePermutation k) h = (Fintype.card (Block n)).descFactorial #(queriesOf k h) *
      ((unif (Perm (Block n))).pr fun P =>
        Contains P (table h (some (), true)) ∧ Contains (run (rounds k pos distinct).link P r) (queriesOf k h)) /
      (unif (Perm (Block n))).pr (Contains · (table h (some (), true))) := by
  have computes (P : Perm (Block n)) : Contains (onePermutation k fun _ => P) (table h (none, true)) ↔
      Contains (run (rounds k pos distinct).link P r) (queriesOf k h) := by
    simp only [Contains, queriesOf, forall_mem_image, onePermutation_eq_run k pos distinct]
    exact forall₂_congr fun e _ => ⟨fun eq => by rw [← eq, xor_cancel], fun eq => by rw [eq, xor_cancel]⟩
  have single (F : (Unit → Perm (Block n)) → Prop) : (unif _).pr F = (unif (Perm (Block n))).pr fun P => F fun _ => P :=
    (pr_unif_equiv (Equiv.funUnique Unit _).symm F).symm
  simp only [ratio, single, computes, card_queriesOf, Unique.forall_iff]

/-- The number of words that we count chains for. -/
def wordCount (r : ℕ) : ℕ := (r + 1) * Fintype.card (Shape r)

/-- **A good key loses `O(M / N)` of its ratio** (Proposition 12.5). -/
theorem Good.deficit_le {base M : ℝ} {j : K} (good : Good γ h base M j) (pos : 0 < r) (c : Consistent ω h)
    (few : ∀ i, #(table h (i, true)) ≤ M) (regime : Regime r (startSize r) (Fintype.card (Block n)) base (wordCount r * M)) :
    deficit (onePermutation (γ j)) h ≤
      rate r (sizeBound r (startSize r)) * (sizeBound r (startSize r) + 1) * (wordCount r * M) / Fintype.card (Block n) := by
  have hbase : 0 < base := by linarith [regime.two_le]
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (few none)
  have count : wordCount r * M = (r + 1) * (Fintype.card (Shape r) * M) := by
    rw [wordCount, Nat.cast_mul, Nat.cast_succ, mul_assoc]
  have shapes : M ≤ Fintype.card (Shape r) * M := le_mul_of_one_le_left hM (Nat.one_le_cast.2 Fintype.card_pos)
  have shapes' := mul_le_mul_of_nonneg_left shapes r.cast_nonneg
  have nonneg := mul_nonneg r.cast_nonneg hM
  have three : 3 * (wordCount r * M) ≤ rate r (sizeBound r (startSize r)) * (wordCount r * M) :=
    mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by positivity)).trans (le_rate _ _)) (by positivity)
  have walks (ℓ : ℕ) (le : ℓ ≤ r) : #((graphOf (γ j) c).walks ℓ) * base ^ (ℓ + 1) ≤ Fintype.card (Shape r) * M := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_walks_le pos c j le)) (by positivity)).trans ?_
    rw [Nat.cast_sum, sum_mul, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun shape _ => good.few_chains shape ℓ le
  have short : (graphOf (γ j) c).Short r := short_of_no_walk (not_nonempty_iff_eq_empty.1 fun some => by
    have := le_mul_of_one_le_left (pow_pos hbase (r + 1)).le (Nat.one_le_cast.2 (card_pos.2 some))
    linarith [walks r le_rfl, regime.moderate, regime.one_le])
  obtain ⟨L, _, _, S, known, todo, light, total⟩ := exists_state pos good.distinct c short (by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith [few (some ()), mul_le_mul_of_nonneg_left (few none) r.cast_nonneg, regime.sparse])
  have risk := S.risk_le regime light (by
      refine (total base hbase.le).trans ((sum_le_sum fun ℓ hℓ => walks ℓ (mem_range.1 hℓ).le).trans ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      linarith)
    (by rw [todo, card_queriesOf]; linarith [few none])
  have close := S.one_sub_risk_le regime
  rw [← le_div_iff₀ (pr_contains_pos S.partialPerm), State.success, known, todo, sdiff_self, bot_eq_empty, card_empty,
    Nat.sub_zero, ← ratio_eq] at close
  exact max_le (div_nonneg (mul_nonneg (mul_nonneg (rate_pos _ _).le (by positivity)) (by positivity)) (Nat.cast_nonneg _))
    (by linarith)

end OneKey.OnePermutation
