import EkexMemory.Pass.Tails

/-! # A random sample of the coordinates

The pass looks for the images of a random sample of the coordinates. It finds most of them, except at the few ambiguous coordinates,
where anything may happen. Which ones it finds may depend on the code. But we may ignore further ones at random until all are
missed equally often, and what then remains is a uniform set. -/

noncomputable section
namespace EkexMemory
open Finset
open Equiv (Perm)
open Classical
variable {α κ Ω : Type} [Fintype κ]

/-- Independent events that fail with probability at most `q` are at least as good as events that fail with probability `q`. -/
theorem thinning {μ : κ → Law α} {E : κ → α → Prop} {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (rare : ∀ k, (μ k).pr (¬E k ·) ≤ q)
    {Enough : (κ → Prop) → Prop} (mono : ∀ s t : κ → Prop, (∀ k, s k → t k) → Enough s → Enough t) :
    ((Law.pi μ).pr fun z => ¬Enough fun k => E k (z k)) ≤ ((coin q).iid κ).pr fun lost => ¬Enough fun k => lost k = false := by
  let drop k a : Law Bool := if E k a then coin (1 - (1 - q) / (μ k).pr (E k)) else .pure true
  have exact k : (μ k).bind (drop k) = coin q := Law.ext' fun φ => by
    have le : 1 - q ≤ (μ k).pr (E k) := by linarith [rare k, (μ k).pr_not (E k)]
    have cancel : (μ k).pr (E k) * ((1 - q) / (μ k).pr (E k)) = 1 - q := by
      rcases eq_or_ne ((μ k).pr (E k)) 0 with zero | ne
      · rw [zero] at le ⊢; linarith
      · field_simp
    simp only [Law.ex_bind, drop, apply_ite (Law.ex · φ), Law.ex_ite, Law.ex_pure]
    rw [ex_coin q0 q1, ex_coin (sub_nonneg.2 (div_le_one_of_le₀ le (Law.pr_nonneg _ _)))
      (sub_le_self _ (div_nonneg (by linarith) (Law.pr_nonneg _ _)))]
    linear_combination (φ false - φ true) * cancel
  rw [Law.iid, ← funext exact, Law.pi_bind, Law.pr_bind]
  refine Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun z short => (Law.pr_eq_one_iff.2 fun lost mem => mt (mono _ _ fun k kept => ?_) short).ge
  by_contra h
  simpa [drop, h, kept, Law.support_pure] using Law.mem_support_pi.1 mem k

variable [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (place : κ ↪ Ω) (search : Ω → Law α)

/-- A uniform order of the coordinates, and the results of the searches at the given places of that order. -/
def sample : Law (Perm Ω × (κ → α)) := (unif (Perm Ω)).bind fun σ => (Law.pi fun k => search (σ (place k))).map (σ, ·)

variable {place search} {Ambiguous : Ω → Prop} {x q K : ℚ} (few : (unif Ω).pr Ambiguous ≤ x)
include few

/-- Few results are wrong. -/
theorem pr_many_wrong {Wrong : Ω → α → Prop} {E₁ : ℕ} (q0 : 0 ≤ (q : ℝ)) (rare : ∀ o, ¬Ambiguous o → (search o).pr (Wrong o) ≤ q)
    (fits : tailFits (Fintype.card κ) (E₁ + 1) (x + q) K) :
    ((sample place search).pr fun y => E₁ + 1 ≤ #{k | Wrong (y.1 (place k)) (y.2 k)}) ≤ 1 / K := by
  refine Dominated.tail (fun z z1 => ?_) fits
  have mean : ((unif Ω).ex fun o => (search o).pr (Wrong o)) ≤ (x + q : ℚ) := by
    refine (Law.ex_mono _ (ψ := fun o => if Ambiguous o then 1 else q) fun o => ?_).trans ?_
    · split_ifs with h; exacts [Law.pr_le_one _ _, rare o h]
    · rw [Law.ex_ite]; push_cast; linarith [mul_nonneg ((unif Ω).pr_nonneg Ambiguous) q0]
  have := ex_prod_sample_le (fun _ => Law.pr_nonneg _ _) mean z1 (univ.map place)
  rw [card_map] at this
  refine le_of_eq_of_le (Law.ex_congr (unif (Perm Ω)) fun σ => ?_) this
  rw [prod_map]
  exact ex_pow_count _ (fun k => Wrong (σ (place k))) univ z

/-- The right results nearly cover a fine set, if most sets of `S₀` coordinates are fine. -/
theorem pr_few_right {Right : Ω → α → Prop} {Fine : Finset Ω → Prop} {S₀ E₀ : ℕ} {δ : ℝ} (rare : ∀ o, ¬Ambiguous o → (search o).pr (¬Right o ·) ≤ q)
    (δ0 : 0 ≤ δ) (fine : ∀ B : Finset Ω, #B = S₀ → ((unif (Perm Ω)).pr fun σ => ¬Fine (B.map σ.toEmbedding)) ≤ δ)
    (misses : tailFits (Fintype.card κ) (Fintype.card κ + 1 - S₀) q K) (fits : tailFits S₀ (E₀ + 1) x K) :
    ((sample place search).pr fun y => ¬∃ B, #B = S₀ ∧ Fine B ∧ #(B.filter Ambiguous) ≤ E₀ ∧
      ∀ o ∈ B, ¬Ambiguous o → ∃ k, y.1 (place k) = o ∧ Right o (y.2 k)) ≤ δ + 2 / K := by
  obtain ⟨q0, q1, K0⟩ := tailFits_range misses
  let Good (B : Finset Ω) : Prop := Fine B ∧ #(B.filter Ambiguous) ≤ E₀
  let Enough (σ : Perm Ω) (kept : κ → Prop) : Prop := ∃ T : Finset κ, #T = S₀ ∧ (∀ k ∈ T, kept k) ∧ Good ((T.map place).map σ.toEmbedding)
  have good (B : Finset Ω) (size : #B = S₀) : ((unif (Perm Ω)).pr fun σ => ¬Good (B.map σ.toEmbedding)) ≤ δ + 1 / K := by
    have : Dominated (unif (Perm Ω)) (fun σ => #((B.map σ.toEmbedding).filter Ambiguous)) S₀ x := fun z z1 => by
      refine le_of_eq_of_le (Law.ex_congr _ fun σ => ?_)
        (size ▸ ex_prod_sample_le (w := fun o => if Ambiguous o then 1 else 0) (fun _ => by positivity) few z1 B)
      rw [← prod_const, prod_filter, prod_map]
      exact prod_congr rfl fun o _ => by by_cases h : Ambiguous (σ o) <;> simp [h]
    exact ((Law.pr_mono _ fun σ h => (not_and_or.1 h).imp_right not_le.1).trans (Law.pr_or_le _ _ _)).trans (add_le_add (fine B size) (this.tail fits))
  have lost := dominated_iid (κ := κ) (μ := coin q) (· = true) univ
  rw [pr_coin q0 q1] at lost
  calc _ ≤ (unif (Perm Ω)).ex fun σ => ((coin q).iid κ).pr fun lost => ¬Enough σ (lost · = false) := by
        refine Law.ex_mono (unif (Perm Ω)) fun σ => le_trans (Law.pr_mono (Law.pi _) fun z => mt ?_)
          (thinning (E := fun k a => Ambiguous (σ (place k)) ∨ Right (σ (place k)) a) q0 q1 (fun k => ?_)
            fun s t le ⟨T, size, kept, good⟩ => ⟨T, size, fun k hk => le k (kept k hk), good⟩)
        · rintro ⟨T, size, kept, good⟩
          refine ⟨_, by simpa using size, good.1, good.2, fun o mem clear => ?_⟩
          obtain ⟨_, placed, rfl⟩ := mem_map.1 mem
          obtain ⟨k, inside, rfl⟩ := mem_map.1 placed
          exact ⟨k, rfl, (kept k inside).resolve_left clear⟩
        · by_cases h : Ambiguous (σ (place k))
          exacts [(Law.pr_eq_zero _ (by simp [h])).trans_le q0, by simpa [h] using rare _ h]
    _ = ((coin q).iid κ).ex fun lost => (unif (Perm Ω)).pr fun σ => ¬Enough σ (lost · = false) := Law.ex_comm _ _ _
    _ ≤ ((coin q).iid κ).ex fun lost => (δ + 1 / K) + if Fintype.card κ + 1 - S₀ ≤ #{k | lost k = true} then 1 else 0 := by
        refine Law.ex_mono _ fun lost => ?_
        split_ifs with many
        · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (by positivity))
        obtain ⟨T, sub, size⟩ := exists_subset_card_eq (s := ({k | lost k = true} : Finset κ)ᶜ) (n := S₀) (by rw [card_compl]; omega)
        rw [add_zero]
        exact (Law.pr_mono _ fun σ => mt fun h => ⟨T, size, fun k hk => by simpa using sub hk, h⟩).trans (good (T.map place) (by simpa using size))
    _ ≤ δ + 2 / K := by
        rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
        linear_combination lost.tail misses

end EkexMemory
