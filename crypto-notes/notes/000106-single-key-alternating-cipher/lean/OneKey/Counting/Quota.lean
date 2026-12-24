import OneKey.Counting.ChainSystem
import OneKey.Counting.Markov

/-!
# The claim, and words of length at most three

A key is rich if it has more chains than its quota. The claim is that at most `M` keys are rich. For the sake of the
induction it allows any sets of known entries at the two ends of the word.
-/

namespace OneKey.Counting
open Finset

/-- The paper's `β`: the number of chains on the positions `s, …, t` that a key would have if the `a i` entries at each
position were linked by chance among `M` keys, times a factor `W` for each pair of positions. -/
noncomputable def quota (W M : ℝ) (a : ℕ → ℝ) (s t : ℕ) : ℝ :=
  W ^ (t - s + 1).choose 2 * (∏ i ∈ Icc s t, a i) / M ^ (t - s)

variable {W M : ℝ} {a : ℕ → ℝ} {r n qmax s t s' t' j : ℕ} {q : ℕ → ℕ}

theorem quota_pos (hW : 0 < W) (hM : 0 < M) (ha : ∀ i, 0 < a i) : 0 < quota W M a s t := by
  have := prod_pos fun i (_ : i ∈ Icc s t) => ha i
  unfold quota
  positivity

theorem choose_two_add (u v : ℕ) : (u + v).choose 2 = u.choose 2 + v.choose 2 + u * v := by
  qify
  simp only [Nat.cast_choose_two, Nat.cast_add]
  ring

/-- The predictions of a key: the quotas on the two sides of a cut multiply to less than `M` times the whole quota. -/
theorem quota_mul_quota_le (hW : 1 ≤ W) (hM : 0 < M) (ha : ∀ i, 0 < a i) (hs : s ≤ j) (ht : j < t) :
    quota W (M / W) a s j * quota W (M / W) a (j + 1) t ≤ quota W M a s t * M / W := by
  have W0 : 0 < W := by linarith
  have pos := mul_pos (quota_pos (s := s) (t := j) W0 (div_pos hM W0) ha)
    (quota_pos (s := j + 1) (t := t) W0 (div_pos hM W0) ha)
  refine (le_mul_of_one_le_right pos.le (one_le_pow₀ hW (n := (j - s) * (t - (j + 1))))).trans_eq ?_
  have split : Icc s t = Icc s j ∪ Icc (j + 1) t := by ext; simp only [mem_union, mem_Icc]; omega
  rw [quota, quota, quota, split, prod_union (disjoint_left.2 fun i => by simp only [mem_Icc]; omega),
    show t - s + 1 = j - s + 1 + (t - (j + 1) + 1) by omega, choose_two_add (j - s + 1),
    show t - s = j - s + (t - (j + 1)) + 1 by omega, div_pow, div_pow]
  field_simp
  ring

theorem mul_le_loss (hr : 1 ≤ r) (hn : 1 ≤ n) : 2 ^ 18 * (r * n) ≤ loss r n := by
  have : (r * n : ℝ) ≤ (r * n) ^ 3 := le_self_pow₀ (by exact_mod_cast Nat.mul_pos hr hn) (by norm_num)
  unfold loss
  linarith

theorem one_le_loss (hr : 1 ≤ r) (hn : 1 ≤ n) : 1 ≤ loss r n := by
  have : (1 : ℝ) ≤ r * n := by exact_mod_cast Nat.mul_pos hr hn
  linarith [mul_le_loss hr hn]

variable {K C α : Type} {c : ChainSystem K C α} {keys : Finset K} {U : ℕ → Finset α}

/-- Sets `U i` of at most `a i` known entries. Strictly between `s` and `t` they are all the known entries. -/
structure Sets (c : ChainSystem K C α) (q : ℕ → ℕ) (s t : ℕ) (U : ℕ → Finset α) (a : ℕ → ℝ) : Prop where
  subset : ∀ i, U i ⊆ c.known i
  pos : ∀ i, 0 < a i
  card_le : ∀ i, #(U i) ≤ a i
  le_budget : ∀ i, a i ≤ q i
  inner : ∀ i, s < i → i < t → U i = c.known i ∧ a i = q i

theorem Sets.mono (h : Sets c q s t U a) (hs : s ≤ s') (ht : t' ≤ t) : Sets c q s' t' U a :=
  { h with inner := fun i _ _ => h.inner i (by omega) (by omega) }

variable [DecidableEq K] [Fintype C] [DecidableEq α]

/-- The keys that exceed their quota. -/
noncomputable def rich (c : ChainSystem K C α) (keys : Finset K) (W M : ℝ) (U : ℕ → Finset α) (a : ℕ → ℝ) (s t : ℕ) :
    Finset K := {k ∈ keys | quota W M a s t < c.count (Icc s t) U k}

/-- The chains of one key have different entries at every position. -/
theorem count_le_card {I : Finset ℕ} (hj : j ∈ I) (U : ℕ → Finset α) (k : K) : c.count I U k ≤ #(U j) :=
  card_le_card_of_injOn (c.entry j) (fun _ hf => (mem_filter.1 hf).2.2 j hj) fun f hf g hg =>
    c.eq_of_key_of_entry j f g ((mem_filter.1 hf).2.1.trans (mem_filter.1 hg).2.1.symm)

theorem rich_single (sets : Sets c q s s U a) : rich c keys W M U a s s = ∅ :=
  filter_false_of_mem fun k _ => not_lt.2 <| by
    simpa [quota] using (Nat.cast_le.2 (count_le_card (c := c) (mem_singleton_self s) U k)).trans (sets.card_le s)

/-- There is a fixed supply of chains of length two. -/
theorem card_rich_pair (sets : Sets c q s (s + 1) U a) (co : c.Codegree keys s (s + 1) n) (hW : 0 < W) (nW : n ≤ W)
    (hM : 0 < M) : #(rich c keys W M U a s (s + 1)) ≤ M := by
  have pair : Icc s (s + 1) = {s, s + 1} := by ext; simp only [mem_Icc, mem_insert, mem_singleton]; omega
  let H : Finset C := {f | c.key f ∈ keys ∧ c.entry s f ∈ U s ∧ c.entry s.succ f ∈ U s.succ}
  have supply : #H ≤ n * #(U s ×ˢ U (s + 1)) := by
    refine card_le_mul_card_image_of_maps_to (f := fun f => (c.entry s f, c.entry (s + 1) f))
      (fun f hf => mem_product.2 (mem_filter.1 hf).2.2) n fun e _ => (card_le_card fun f hf => ?_).trans (co e.1 e.2)
    simp only [H, mem_filter, mem_univ, true_and, Prod.ext_iff, pair, forall_mem_insert, mem_singleton, forall_eq] at hf ⊢
    exact ⟨hf.1.1, hf.2.1, hf.2.2, sets.subset _ hf.1.2.1, sets.subset _ hf.1.2.2⟩
  refine le_of_mul_le_mul_right ?_ (quota_pos (s := s) (t := s + 1) hW hM sets.pos)
  calc _ ≤ (#H : ℝ) := card_mul_le_of_fibres (g := c.key) fun k hk => by
        refine (mem_filter.1 hk).2.le.trans (Nat.cast_le.2 (card_le_card fun f hf => ?_))
        simp only [H, mem_filter, mem_univ, true_and] at hf ⊢
        exact ⟨⟨hf.1 ▸ (mem_filter.1 hk).1, hf.2 _ (by simp), hf.2 _ (by simp)⟩, hf.1⟩
    _ ≤ n * (#(U s) * #(U (s + 1))) := by rw [card_product] at supply; exact_mod_cast supply
    _ ≤ W * (a s * a (s + 1)) :=
        mul_le_mul nW (mul_le_mul (sets.card_le _) (sets.card_le _) (Nat.cast_nonneg _) (sets.pos s).le)
          (by positivity) hW.le
    _ = _ := by
        rw [quota, Nat.add_sub_cancel_left, prod_Icc_succ_top (Nat.le_succ s), Icc_self, prod_singleton, Nat.choose_self]
        field_simp

/-- Sum-capture limits the supply of chains of length three. -/
theorem card_rich_triple [Fintype K] (sets : Sets c q s (s + 2) U a) (sc : c.SumCapture n (q (s + 1)) s) (hn : 1 ≤ n)
    (nW : 4 * n ≤ W) (hM : 0 < M) (small : M ≤ 2 ^ n) : #(rich c keys W M U a s (s + 2)) ≤ M := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have β0 : 0 < quota W M a s (s + 2) := quota_pos (by linarith) hM sets.pos
  have total := (card_filter_mul_le_sum keys (c.count (Icc s (s + 2)) U)
    (quota W M a s (s + 2) < c.count (Icc s (s + 2)) U ·) (b := max 1 (quota W M a s (s + 2)))
    fun k hk => max_le (Nat.one_le_cast.2 (Nat.cast_pos.1 (β0.trans hk))) hk.le).trans (sc U sets.subset)
  have volume : (4 * n) ^ 3 * (#(U s) * q (s + 1) * #(U (s + 2)) : ℝ) ≤ max 1 (quota W M a s (s + 2)) * M ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg M))
    rw [quota, Nat.add_sub_cancel_left, div_mul_cancel₀ _ (by positivity), prod_Icc_succ_top (by omega),
      prod_Icc_succ_top (by omega), Icc_self, prod_singleton, (sets.inner (s + 1) (by omega) (by omega)).2,
      show Nat.choose (2 + 1) 2 = 3 from rfl]
    have := (sets.pos s).le
    have : 0 ≤ W := by linarith
    gcongr ?_ ^ 3 * (?_ * _ * ?_) <;> exact sets.card_le _
  have b1 := le_max_left 1 (quota W M a s (s + 2))
  generalize max 1 (quota W M a s (s + 2)) = b at total volume b1
  have n3 : (n : ℝ) ≤ n ^ 3 := le_self_pow₀ n1 (by norm_num)
  have chance : n * (4 * q (s + 1) * #(U s) * #(U (s + 2)) / (3 * 2 ^ n) : ℝ) ≤ M * b / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right n3 (show (0 : ℝ) ≤ #(U s) * q (s + 1) * #(U (s + 2)) by positivity),
      mul_le_mul_of_nonneg_left small (show 0 ≤ M * b by positivity), show 0 ≤ b * M ^ 2 by positivity]
  have noise : √(n * q (s + 1) * #(U s) * #(U (s + 2))) ≤ M * b / (8 * n) := by
    rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left b1 (show 0 ≤ b * M ^ 2 by positivity)]
  rw [le_div_iff₀ (by positivity)] at noise
  exact le_of_mul_le_mul_right (total.trans (by linarith)) (by linarith)

end OneKey.Counting
