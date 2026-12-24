import CliqueToHypergraph.Reduction.Parts
import CliqueToHypergraph.Reduction.Parameters
import CliqueToHypergraph.Forgery.Dichotomy
import CliqueToHypergraph.Learning.Step
import CliqueToHypergraph.Ladder.Climb
import CliqueToHypergraph.Ladder.Top

/-!
# Putting the forgery and the ladder together (Construction 5.6)

A score that does not fool the solver can be learned, so the ladder applies. It gives a score that responds and either
fools the solver or is quiet. In the first case the solver finds a rich set, and in the second the score finds one
itself.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset Function

variable {h t d n : ℕ}

/-- The circuit behind `win` lists a rich set with probability `p` from every ideal table for the clique `Y`. -/
def SolvesIdeal (μ₀ p : ℝ) (win : (Entry d n → Bool) → Finset (Fin n) → ℝ) (Y : Trace h t d n) : Prop :=
  ∀ μ means, μ₀ ≤ μ → PairwiseBiased (verts · ⊆ Y.inC) μ means → p ≤ (means.bind signs).ex (win · Y.inR)

theorem Parameters.forgeryBounds {α : ℝ} {Γ : ℕ} (B : Parameters d α h n Γ) {Y : Trace h (factors d) d n}
    (typical : Y.Typical α) : ForgeryBounds α Y.inA Y.inB := by
  refine ⟨B.pos, B.small, B.large, by unfold factors extra; omega,
    fun _ => (typical _).1, fun _ => (typical _).2, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul h]
    linarith [mul_le_mul_of_nonneg_right B.few_rows n.cast_nonneg, n.cast_nonneg (α := ℝ)]
  · have few : (Y.inA.card : ℝ) ≤ h * (2 * √n) := by
      rw [Y.card_inA, Nat.cast_sum]
      exact (sum_le_sum fun b _ => (typical _).2).trans_eq (by simp)
    linarith [mul_le_mul_of_nonneg_right B.few_rows (Real.sqrt_nonneg n), Real.sqrt_nonneg n,
      mul_le_mul_of_nonneg_left few (mul_nonneg (sq_nonneg α) (factors d).cast_nonneg)]

/-- **Lemmas 5.3 to 5.5.** For each clique there is a class of scores that can be learned, such that every other score
that responds to the clique gives a forgery that fools the solver. -/
theorem fooled_or_learnable (d : ℕ) : ∃ K₀ K : ℕ, ∀ (α T p : ℝ) (h n Γ Z : ℕ), Parameters d α h n Γ → n ≤ Z →
    ∀ win : (Entry d n → Bool) → Finset (Fin n) → ℝ, Lists Z T win → ∀ Y : Trace h (factors d) d n,
    ∃ predicts : (Row h n → ℝ) → Prop, Learnable Γ (Z ^ K + n) K₀ predicts ∧
      (Y.Typical α → SolvesIdeal (leastBias d h α) p win Y → ∀ r : Row h n → ℝ, (∀ y, |r y| ≤ 1) →
        α ^ (6 * h) ≤ |response (α ^ 3) (· ∈ Y.inA) r| → ¬ predicts r →
          p - 0.011 ≤ (forged α verts (copies (factors d) r) Y.inA Y.inB Y.inC).ex (win · Y.inR)) := by
  obtain ⟨K₁, tossable⟩ := Lists.tossable
  obtain ⟨K₂, dichotomy⟩ := fooled_or_predicts
  obtain ⟨K₀, learning⟩ := learnable_of_predictor (factors d)
  refine ⟨K₀, ?_⟩
  apply Exists.intro
  intro α T p h n Γ Z B hn win lists Y
  have large := B.large
  have pos := B.pos
  have hΓ : 1 ≤ Γ := by exact_mod_cast B.one_le_Γ
  by_cases good : Y.Typical α ∧ SolvesIdeal (leastBias d h α) p win Y
  · have hQ : n ≤ n ^ (d + extra d) := Nat.le_self_pow (by unfold extra; omega) n
    obtain ⟨Φ, predictor, either⟩ := dichotomy (Inner h n) (Outer d n) (Entry d n) (factors d) n (n ^ (d + extra d))
      (Z ^ K₁ + n ^ (d + extra d) + factors d * Fintype.card (Inner h n)) (by omega) card_entry_le (by omega) (by omega)
      verts verts_injective verts_nonempty α _ p Y.inA Y.inB Y.inC (B.forgeryBounds good.1)
      (by unfold leastBias; positivity) B.steady _ ((tossable _ n Z T win (by omega) hn lists Y.inR).mono (by omega))
      (fun _ => lists.nonneg _ _) good.2
    have gain : ((n ^ (d + extra d)) ^ 6) ^ 2 < Γ ^ factors d :=
      calc _ < (((Γ ^ 20) ^ (d + extra d)) ^ 6) ^ 2 := Nat.pow_lt_pow_left
            (Nat.pow_lt_pow_left (Nat.pow_lt_pow_left B.xor (by unfold extra; omega)) (by omega)) (by omega)
        _ = _ := by simp only [← pow_mul]; exact congrArg _ (by unfold factors; omega)
    have learnable (Q W : ℕ) (hQ : 0 < Q) (gain : (Q ^ 6) ^ 2 < Γ ^ factors d) (predictor : Predictor W Φ) :=
      learning (Inner h n) Γ (W + Q ^ 6 + Γ + 1) (1 / (Q : ℝ) ^ 6) (by omega) hΓ (by omega)
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : Q ^ 6 ≤ W + Q ^ 6 + Γ + 1)))
        (by rw [div_pow, one_pow, one_div_mul_eq_div, one_lt_div (by positivity)]; exact_mod_cast gain) Φ
        (predictor.mono (by omega))
    refine ⟨_, (learnable _ _ (by omega) gain predictor).mono (Nat.le_add_right_of_le ?_),
      fun _ _ r bounded responds unseen => (either _ (abs_copies_le _ bounded) ?_).resolve_right unseen⟩
    · have := B.stages_le_n.trans hn
      have := B.Γ_le_n.trans hn
      poly_size
    · rw [response_copies _ _ (· ∈ Y.inA), leastBias, mul_div_cancel₀ _ two_ne_zero]
      exact (pow_le_pow_left₀ (by positivity) responds _).trans_eq ((even_two_mul _).pow_abs _)
  · refine ⟨fun _ => False, fun _ _ _ _ _ _ _ _ often => ?_, fun typical solves => (good ⟨typical, solves⟩).elim⟩
    exact absurd (often.trans_eq (Law.pr_false _)) (not_le.2 (one_div_pos.2 (Nat.cast_pos.2 hΓ)))

/-- What the reduction tries with a score `r`, and its chance of a rich set: mark vertices by the score itself, or guess
how many vertices of the clique each part `B` has, forge a table and give it to the solver. -/
def attempt (α T : ℝ) (win : (Entry d n → Bool) → Finset (Fin n) → ℝ) (r : GraphScore h n) :
    Option (Fin t → Fin (n + 1)) → View h t d n → Finset (Fin n) → ℝ
  | none => fun G Y => (markByScore (α ^ 3) (r G.inner) G.ra).pr fun V => Rich T Y (marked V)
  | some k => fun G Y => (forge α (fun i => tuning α n (k i)) verts (copies t (r G.inner)) G.ab G.cb).ex (win · Y)

/-- Each attempt has a circuit of polynomial size. -/
theorem lists_attempt (t d : ℕ) : ∃ K K' : ℕ, ∀ (α T : ℝ) (h n Z : ℕ), 2 ≤ Z → n ≤ Z →
    ∀ win : (Entry d n → Bool) → Finset (Fin n) → ℝ, Lists Z T win →
    ∀ r : GraphScore h n, EasyReal Z (uncurry r) → (∀ H y, |r H y| ≤ 1) →
    ∀ guess : Option (Fin t → Fin (n + 1)), Lists (Z ^ K + Z ^ K') T (attempt α T win r guess) := by
  apply Exists.intro
  apply Exists.intro
  rintro α T h n Z hZ hn win lists r hr bounded (_ | k)
  · refine Lists.mono ?_ (Nat.le_add_right _ _)
    apply Lists.mono
    · apply RandomCirc.lists
      unfold markByScore View.inner View.ra
      easy_rules [hr.call₂]
    · poly_size
  · refine Lists.mono ?_ (Nat.le_add_left _ _)
    apply Lists.mono
    · apply lists.after
      have score {X : Type} [Bits X] {s : ℕ} {H : X → InnerGraph h n} {y : X → Fin t × Inner h n → Bool}
          (easy : EasyReal s fun x => ∏ i, r (H x) fun v => y x (i, v)) :
          Tossable (17 * (s + 3) ^ 4 + 1) fun x => copies t (r (H x)) (y x) :=
        easy.tossable fun _ => abs_copies_le _ (bounded _) _
      unfold forge rowMean rowProduct View.inner View.ab View.cb
      easy_rules [hr.call₂, score, Tossable.toss (Tossable.ex _ _)]
    · poly_size

/-- **From a solver for ideal tables to a rich set.** Whatever the law `π` of the clique is, a circuit of polynomial
size does nearly as well on the graph as the solver does on ideal tables. -/
theorem lists_from_view (d : ℕ) : ∃ K : ℕ, ∀ (α p : ℝ) (h n Γ Z : ℕ), Parameters d α h n Γ → n ≤ Z → p ≤ 1 →
    ∀ win : (Entry d n → Bool) → Finset (Fin n) → ℝ, Lists Z (1 / α ^ 2) win →
      (∀ Y : Trace h (factors d) d n, Y.Typical α → SolvesIdeal (leastBias d h α) p win Y) →
    ∀ π : Law (Trace h (factors d) d n), (∀ Y ∈ π.support, ∀ part, (Y part).card ≤ 2 * √n) →
      0.999 ≤ π.pr (·.Typical α) →
    ∃ best : View h (factors d) d n → Finset (Fin n) → ℝ, Lists (Z ^ K) (1 / α ^ 2) best ∧
      p - 0.013 ≤ π.ex fun Y => Y.view.ex (best · Y.inR) := by
  classical
  obtain ⟨K₀, K₁, forgery⟩ := fooled_or_learnable d
  obtain ⟨K₂, climb⟩ := ladder K₀
  obtain ⟨K₃, K₄, small⟩ := lists_attempt (factors d) d
  apply Exists.intro
  intro α p h n Γ Z B hn hp win lists solves π sparse typical
  have pos := B.pos
  have hZ : 2 ≤ Z := by have := B.large; omega
  choose predicts learnable fooled using forgery α _ p h n Γ Z B hn win lists
  obtain ⟨scores, few, easy, useful⟩ := climb α h n Γ (Z ^ K₁ + n) B.toLadderBounds (by omega) _ π Trace.inA
    (fun Y hY b => by simpa using sparse Y hY _) predicts learnable
  obtain ⟨best, listed, tried⟩ := Lists.every fun k : scores × Option (Fin (factors d) → Fin (n + 1)) =>
    small α _ h n (Z + (Z ^ K₁ + n) ^ K₂) (by omega) (by omega) win (lists.mono (by omega)) k.1
      ((easy _ k.1.2).1.mono (by omega)) (easy _ k.1.2).2 k.2
  refine ⟨best, listed.mono ?_, ?_⟩
  · have : Fintype.card scores ≤ Z :=
      (Fintype.card_coe _).trans_le (few.trans (Nat.lt_two_pow_self.trans_le (B.le_n.1.trans hn)))
    poly_size
  -- Given the inner graph, the other pairs are still those of a fresh random graph with a clique.
  have wins (Y : Trace h (factors d) d n) (typical : Y.Typical α) (H r) (hr : r ∈ scores)
      (responds : α ^ (6 * h) ≤ |response (α ^ 3) (· ∈ Y.inA) (r H)|)
      (either : ¬ predicts Y (r H) ∨ normSq (r H) ≤ 2000 / 2 ^ h.choose 2) :
      p - 0.011 ≤ (Y.viewGiven H).ex (best · Y.inR) := by
    obtain unseen | quiet := either
    · let guess (i) : Fin (n + 1) := ⟨(Y.inB i).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
      refine (fooled Y typical (solves Y typical) _ ((easy r hr).2 H) responds unseen).trans <| le_trans ?_ <|
        Law.ex_mono _ fun G => tried (⟨r, hr⟩, some guess) G _
      exact Law.ex_mono (crossEdges _ _) fun ab => Law.ex_mono (crossEdges _ _) fun cb =>
        (Law.ex_const (planted _ _) _).ge
    have α1 : α ≤ 1 := by linarith [B.small]
    have many := mul_le_mul_of_nonneg_left (typical (.inr (.inr none))).1 (pow_pos pos (6 * h)).le
    have marks := le_pr_rich_markByScore (Y := Y.inR) (by rw [abs_of_pos (by positivity)]; exact pow_le_one₀ pos.le α1)
      (one_le_one_div (pow_pos pos 2) (pow_le_one₀ pos.le α1)) (by positivity) ((easy r hr).2 H) responds
      (quiet.trans B.quiet) (B.many.trans many) <| le_trans (le_of_eq <| by
        rw [mul_pow, mul_pow, Real.sq_sqrt n.cast_nonneg]; field_simp) (pow_le_pow_left₀ (by positivity) many 2)
    refine le_trans (by linarith) (marks.trans (le_trans ?_ (Law.ex_mono _ fun G => tried (⟨r, hr⟩, none) G _)))
    exact Law.const_le_ex (crossEdges _ _) fun ab => Law.const_le_ex (crossEdges _ _) fun cb => le_rfl
  calc p - 0.013 ≤ p - 0.011 - 2 + (_ + _) := le_trans (by linarith) (add_le_add le_rfl (add_le_add typical useful))
    _ ≤ _ := ?_
  rw [Law.pr_eq, ← Law.ex_add, ← π.ex_const (p - 0.011 - 2), ← Law.ex_add]
  refine π.ex_mono fun Y => ?_
  rw [Y.view_eq, Law.ex_bind, ← add_assoc, ← (innerGraph Y.inA).ex_const (_ + ite _ _ _), Law.pr_eq, ← Law.ex_add]
  refine Law.ex_mono _ fun H => ?_
  have nonneg := (Y.viewGiven H).ex_nonneg _ fun G => listed.nonneg G Y.inR
  split_ifs with typical useful
  · obtain ⟨r, hr, responds, either⟩ := useful fun b => by simpa using (typical _).1
    linarith [wins Y typical H r hr responds either]
  all_goals linarith

end CliqueToHypergraph
