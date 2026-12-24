import Shared.Probability.Uniform
import Shared.Probability.Distance

/-!
# From sampled preimages to a deterministic attack

Lemma 13.1 of the paper, apart from the oracles. A *puzzle* is a law of pairs: a public string `y`, such as an image or
a transcript, and a solution, such as the input or Bob's key. Suppose that we can sample, approximately, from the
solutions given `y`. An adversary has to be a function, so its coins are fixed once and for all, and a single sample
would too often be an unlucky one. The attack therefore takes many samples for each `y` and answers with the most
frequent. The same attack serves against one-way functions and against key agreement.
-/

noncomputable section
namespace OneWayHelp

variable {Y K Y' K' : Type}

/-- The function `g` solves the puzzle `μ`, up to `γ`, in both of the senses that we need. -/
structure Solves (γ : ℝ) (μ : Law (Y × K)) (g : Y → K) : Prop where
  /-- Its answer is almost always a possible solution. This inverts a function. -/
  possible : 1 - γ ≤ μ.pr fun p => (p.1, g p.1) ∈ μ.support
  /-- It finds the actual solution a quarter as often as any function can. This breaks a key agreement. -/
  likely : ∀ g' : Y → K, (μ.pr fun p => g' p.1 = p.2) / 4 - γ ≤ μ.pr fun p => g p.1 = p.2

theorem Solves.mono {γ γ' : ℝ} {μ : Law (Y × K)} {g : Y → K} (h : Solves γ μ g) (le : γ ≤ γ') : Solves γ' μ g :=
  ⟨by linarith [h.possible], fun g' => by linarith [h.likely g']⟩

/-- A puzzle may be rewritten in any way that can be undone. -/
theorem Solves.of_map {γ : ℝ} {μ : Law (Y × K)} {g : Y' → K'} {e : Y → Y'} {f : K → K'} (e' : Y' → Y) {f' : K' → K}
    (h : Solves γ (μ.map (Prod.map e f)) g) (undo : ∀ p ∈ μ.support, e' (e p.1) = p.1 ∧ f' (f p.2) = p.2) :
    Solves γ μ fun y => f' (g (e y)) where
  possible := h.possible.trans <| (μ.pr_map _ _).trans_le <| μ.pr_mono_support fun p hp mem => by
    obtain ⟨q, hq, same⟩ := Law.mem_support_map.1 mem
    obtain ⟨fst, snd⟩ : e q.1 = e p.1 ∧ f q.2 = g (e p.1) := Prod.mk.inj same
    have : p.1 = q.1 := by rw [← (undo p hp).1, ← fst, (undo q hq).1]
    rwa [← snd, (undo q hq).2, this]
  likely g' := by
    have there : (μ.pr fun p => g' p.1 = p.2) ≤ (μ.map (Prod.map e f)).pr fun p => f (g' (e' p.1)) = p.2 :=
      (μ.pr_mono_support fun p hp right => by simp [(undo p hp).1, right]).trans_eq (μ.pr_map _ _).symm
    have back : ((μ.map (Prod.map e f)).pr fun p => g p.1 = p.2) ≤ μ.pr fun p => f' (g (e p.1)) = p.2 :=
      (μ.pr_map _ _).trans_le (μ.pr_mono_support fun p hp right => (congrArg f' right).trans (undo p hp).2)
    linarith [h.likely fun y => f (g' (e' y))]

/-! ## The most frequent sample -/

section Mode
variable {m : ℕ}

open Classical in
/-- The number of samples equal to `k`. -/
def occurrences (x : Fin m → K) (k : K) : ℕ := (Finset.univ.filter fun i => x i = k).card

/-- One of the most frequent samples. -/
def mode (x : Fin (m + 1) → K) : K := x (Finite.exists_max fun i => occurrences x (x i)).choose

theorem occurrences_le_mode (x : Fin (m + 1) → K) (k : K) : occurrences x k ≤ occurrences x (mode x) := by
  by_cases h : ∃ i, x i = k
  · obtain ⟨i, rfl⟩ := h
    exact (Finite.exists_max fun i => occurrences x (x i)).choose_spec i
  · have : occurrences x k = 0 := by simpa [occurrences] using h
    omega

/-- The law of the most frequent of `m + 1` samples. -/
def plurality (m : ℕ) (ν : Law K) : Law K := (ν.iid (Fin (m + 1))).map mode

theorem pr_plurality_le (ν : Law K) (E : K → Prop) : (plurality m ν).pr E ≤ (m + 1) * ν.pr E := by
  have union := (ν.iid (Fin (m + 1))).pr_exists_le_card_mul_const (E := fun i x => E (x i))
    fun i => (Law.pr_pi_apply (fun _ => ν) i E).le
  rw [Fintype.card_fin, Nat.cast_succ] at union
  exact (Law.pr_map _ _ _).trans_le (le_trans (Law.pr_mono _ fun x h => ⟨_, h⟩) union)

/-- A value rarely comes first if another is much more likely. Bet on each sample so that `k` doubles the capital and
`k'` halves it. The expected capital shrinks exponentially, and `k` can come first only if nothing is lost. -/
theorem mass_plurality_le (ν : Law K) {k k' : K} {γ : ℝ} (nonneg : 0 ≤ γ) (gap : ν.mass k + γ < ν.mass k' / 4) :
    (plurality m ν).mass k ≤ Real.exp (-γ) ^ (m + 1) := by
  classical
  have mass := ν.mass_nonneg k
  have ne : k ≠ k' := by rintro rfl; linarith
  let bet (z : K) : ℝ := (if z = k then 2 else 1) / if z = k' then 2 else 1
  have bet_nonneg (z : K) : 0 ≤ bet z := by simp only [bet]; split_ifs <;> norm_num
  have capital (x : Fin (m + 1) → K) (c : K) : ∏ i, (if x i = c then 2 else 1 : ℝ) = 2 ^ occurrences x c := by
    rw [← Finset.prod_filter, Finset.prod_const, occurrences]
  have once : ν.ex bet = 1 + ν.mass k - ν.mass k' / 2 := by
    have (z : K) : bet z = 1 + (if z = k then 1 else 0) - (if z = k' then 1 else 0) / 2 := by
      simp only [bet]
      split_ifs with h h' <;> first | exact absurd (h.symm.trans h') ne | norm_num
    rw [ν.ex_congr this, ν.ex_sub, ν.ex_add, ν.ex_div_const, ν.ex_const, Law.mass_def, Law.mass_def, ν.pr_eq, ν.pr_eq]
  calc (plurality m ν).mass k
      ≤ (ν.iid (Fin (m + 1))).ex fun x => ∏ i, bet (x i) := by
        refine (Law.mass_map _ _ _).trans_le
          (Law.pr_le_ex _ (fun x => Finset.prod_nonneg fun i _ => bet_nonneg _) fun x first => ?_)
        rw [Finset.prod_div_distrib, capital, capital, one_le_div (by positivity)]
        exact pow_le_pow_right₀ one_le_two (first ▸ occurrences_le_mode x k')
    _ = ν.ex bet ^ (m + 1) := (Law.ex_pi_prod (fun _ => ν) fun _ => bet).trans (by simp)
    _ ≤ _ := pow_le_pow_left₀ (ν.ex_nonneg _ bet_nonneg) (by linarith [Real.add_one_le_exp (-γ)]) _

theorem pr_plurality_unlikely [Fintype K] (ν : Law K) {γ : ℝ} (nonneg : 0 ≤ γ) :
    ((plurality m ν).pr fun k => ∃ k', ν.mass k + γ < ν.mass k' / 4) ≤ Fintype.card K * Real.exp (-γ) ^ (m + 1) := by
  classical
  rw [Law.pr_eq_sum, Finset.sum_filter, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
  split_ifs with h
  · exact mass_plurality_le ν nonneg h.choose_spec
  · positivity

end Mode

/-! ## The attack -/

/-- The puzzle `μ`, with its solution replaced by a sample from `ν y`. -/
def resampled (μ : Law (Y × K)) (ν : Y → Law K) : Law (Y × K) := μ.bind fun p => (ν p.1).map fun k => (p.1, k)

/-- The answer `k` to `y` is impossible, or much less likely than another. -/
def PoorAnswer (γ : ℝ) (μ : Law (Y × K)) (ν : Y → Law K) (y : Y) (k : K) : Prop :=
  (y, k) ∉ μ.support ∨ ∃ k', (ν y).mass k + γ < (ν y).mass k' / 4

theorem solves_of_rarely_poor {γ : ℝ} {μ : Law (Y × K)} {ν : Y → Law K} {g : Y → K}
    (h : (μ.pr fun p => PoorAnswer γ μ ν p.1 (g p.1)) + 2 * statDist μ (resampled μ ν) ≤ γ) : Solves (2 * γ) μ g := by
  classical
  have near := close_statDist μ (resampled μ ν)
  have dist := near.nonneg
  have poor := μ.pr_nonneg fun p => PoorAnswer γ μ ν p.1 (g p.1)
  refine ⟨?_, fun g' => ?_⟩
  · have := μ.pr_mono (E := fun p => (p.1, g p.1) ∉ μ.support) (E' := fun p => PoorAnswer γ μ ν p.1 (g p.1))
      fun _ => .inl
    rw [μ.pr_not] at this
    linarith
  · have hits (f : Y → K) : ((resampled μ ν).pr fun p => f p.1 = p.2) = μ.ex fun p => (ν p.1).mass (f p.1) :=
      (μ.pr_bind _ _).trans (μ.ex_congr fun p => (Law.pr_map _ _ _).trans (Law.pr_congr _ fun _ => eq_comm))
    have each (p : Y × K) :
        (ν p.1).mass (g' p.1) / 4 ≤ (ν p.1).mass (g p.1) + γ + if PoorAnswer γ μ ν p.1 (g p.1) then 1 else 0 := by
      split_ifs with bad
      · linarith [(ν p.1).mass_le_one (g' p.1), (ν p.1).mass_nonneg (g p.1)]
      · exact (not_lt.1 fun lt => bad (.inr ⟨_, lt⟩)).trans_eq (add_zero _).symm
    have mean := μ.ex_mono each
    rw [μ.ex_div_const, μ.ex_add, μ.ex_add, μ.ex_const, ← μ.pr_eq, ← hits, ← hits] at mean
    linarith [near.pr_le fun p => g' p.1 = p.2, near.symm.pr_le fun p => g p.1 = p.2]

/-- **Lemma 13.1.** Answer each `y` with the most frequent of `m + 1` samples from `ν y`. If `ν` is close to the law of
the solution given `y`, then the resulting function almost certainly solves the puzzle. -/
theorem pr_not_solves_le [Finite Y] [Fintype K] (μ : Law (Y × K)) (ν : Y → Law K) (m : ℕ) {γ : ℝ} (pos : 0 < γ) :
    ((Law.pi fun y => plurality m (ν y)).pr fun g => ¬Solves (2 * γ) μ g) ≤
      ((m + 3) * statDist μ (resampled μ ν) + Fintype.card K * Real.exp (-γ) ^ (m + 1)) / γ := by
  classical
  set π := Law.pi fun y => plurality m (ν y)
  have dist := statDist_nonneg μ (resampled μ ν)
  have impossible : (μ.ex fun p => (ν p.1).pr fun k => (p.1, k) ∉ μ.support) ≤ statDist μ (resampled μ ν) := by
    have := (close_statDist μ (resampled μ ν)).symm.pr_le (· ∉ μ.support)
    rw [(Law.pr_eq_zero_iff (μ := μ)).2 fun _ h => not_not.2 h, zero_add] at this
    exact le_trans (by rw [resampled, Law.pr_bind]; simp only [Law.pr_map, le_refl]) this
  have poor : (π.ex fun g => μ.pr fun p => PoorAnswer γ μ ν p.1 (g p.1)) ≤
      (m + 1) * statDist μ (resampled μ ν) + Fintype.card K * Real.exp (-γ) ^ (m + 1) :=
    calc _ = μ.ex fun p => π.pr fun g => PoorAnswer γ μ ν p.1 (g p.1) := π.ex_comm μ _
      _ ≤ μ.ex fun p =>
          (m + 1) * ((ν p.1).pr fun k => (p.1, k) ∉ μ.support) + Fintype.card K * Real.exp (-γ) ^ (m + 1) :=
        μ.ex_mono fun p => (Law.pr_pi_apply (fun y => plurality m (ν y)) p.1 (PoorAnswer γ μ ν p.1)).trans_le <|
          (Law.pr_or_le _ _ _).trans (add_le_add (pr_plurality_le _ _) (pr_plurality_unlikely _ pos.le))
      _ ≤ _ := by rw [μ.ex_add, μ.ex_const, μ.ex_const_mul]; gcongr
  calc _ ≤ π.pr fun g => γ < (μ.pr fun p => PoorAnswer γ μ ν p.1 (g p.1)) + 2 * statDist μ (resampled μ ν) :=
        π.pr_mono fun g h => not_le.1 fun le => h (solves_of_rarely_poor le)
    _ ≤ _ := π.pr_gt_le (fun g => add_nonneg (μ.pr_nonneg _) (by positivity)) pos
    _ ≤ _ := by rw [π.ex_add, π.ex_const]; exact div_le_div_of_nonneg_right (by linarith) pos.le

end OneWayHelp
