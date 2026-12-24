import CliqueToHypergraph.Circuits.Predictor

/-!
# Combining predictors

Predictors can be averaged and multiplied, and a value of the score at a point that is known in advance is itself a
predictor. The circuits of the XOR lemma are made in these three ways.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {D X Y Ω : Type} [Bits X] [Bits Y] {s t : ℕ} {Φ Ψ : (D → ℝ) → X → ℝ}

private theorem tossable_rewire {g : Y → ℝ} (hg : Tossable s g) {f : X → Y} (hf : IsProj f) :
    Tossable s fun x => g (f x) :=
  let ⟨C, small, e⟩ := hg.toss
  ⟨fun _ => hg.bounded _, (RandomCirc.mix_support C fun c hc => .pure ((small c hc).comp_proj hf)).congr fun _ => e _⟩

namespace Predictor

/-- A predictor whose queries and circuit are functions of some coins. -/
theorem of_coins {Q : Type} [Fintype Q] (μ : Law Ω) (query : Ω → Q → D) (run : Ω → (Q → Bool) × X → ℝ)
    (few : Fintype.card Q ≤ s) (small : ∀ ω ∈ μ.support, Tossable s (run ω))
    (mean : ∀ r : D → ℝ, (∀ y, |r y| ≤ 1) → ∀ x,
      Φ r x = μ.ex fun ω => (signs fun q => r (query ω q)).ex fun answers => run ω (answers, x)) :
    Predictor s Φ := by
  refine ⟨Q, inferInstance, μ.map fun ω => (query ω, run ω), few, fun c hc => ?_, mean⟩
  obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 hc
  exact small ω hω

theorem mono (h : Predictor s Φ) (le : s ≤ t) : Predictor t Φ :=
  let ⟨Q, _, C, few, small, mean⟩ := h
  ⟨Q, _, C, few.trans le, fun c hc => (small c hc).mono le, mean⟩

theorem bounded (h : Predictor s Φ) {r : D → ℝ} (hr : ∀ y, |r y| ≤ 1) (x : X) : |Φ r x| ≤ 1 := by
  obtain ⟨Q, _, C, -, small, mean⟩ := h
  rw [mean r hr]
  exact (C.abs_ex_le _).trans <| C.ex_le_const_support fun c hc =>
    Law.abs_ex_le_const _ fun _ => (small c hc).bounded _

/-- A predictor of size `s` may as well make exactly `s` queries, and toss all its coins in advance. -/
theorem exists_circuits [Nonempty D] (h : Predictor s Φ) :
    ∃ C : Law ((Fin s → D) × ((Fin s → Bool) × X → Bool)), (∀ c ∈ C.support, LocalCirc c.2 s) ∧
      ∀ r : D → ℝ, (∀ y, |r y| ≤ 1) → ∀ x,
        Φ r x = C.ex fun c => (signs fun q => r (c.1 q)).ex fun answers => sgn (c.2 (answers, x)) := by
  obtain ⟨Q, _, C, few, small, mean⟩ := h
  obtain ⟨e⟩ : Nonempty (Q ↪ Fin s) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  have : Nonempty (Law ((Q → Bool) × X → Bool)) := ⟨Law.pure fun _ => true⟩
  choose! F cheap toss using fun c hc => (small c hc).toss
  refine ⟨C.bind fun c => (F c).map fun f =>
    (Function.extend e c.1 fun _ => Classical.arbitrary D, fun z => f (fun q => z.1 (e q), z.2)), fun c' hc' => ?_,
    fun r hr x => (mean r hr x).trans (C.ex_congr_support fun c hc => ?_)⟩
  · obtain ⟨c, hc, hc'⟩ := Law.mem_support_bind.1 hc'
    obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 hc'
    exact (cheap c hc f hf).comp_proj (by fun_prop)
  · have tossed (z : (Q → Bool) × X) : c.2 z = (F c).ex fun f => sgn (f z) :=
      ((small c hc).ex_sgn z).symm.trans (congrArg (Law.ex · sgn) (toss c hc z))
    simp only [tossed]
    refine (Law.ex_comm _ _ _).trans ((F c).ex_congr fun f => ?_)
    have padded := signs_map_comp (fun j => r (Function.extend e c.1 (fun _ => Classical.arbitrary D) j)) e.injective
    simp only [e.injective.extend_apply] at padded
    rw [← padded]
    rfl

theorem rewire (h : Predictor s Φ) {f : Y → X} (hf : IsProj f) : Predictor s fun r y => Φ r (f y) := by
  obtain ⟨Q, _, C, few, small, mean⟩ := h
  exact of_coins C (·.1) (fun c z => c.2 (z.1, f z.2)) few
    (fun c hc => tossable_rewire (small c hc) (by fun_prop)) fun r hr y => mean r hr _

/-- The score at a fixed point. -/
theorem query (y : D) : Predictor 1 fun (r : D → ℝ) (_ : X) => r y :=
  of_coins (Q := Unit) (Law.pure ()) (fun _ _ => y) (fun _ z => sgn (z.1 ())) (by simp)
    (fun _ _ => .sgn (IsProj.localCirc (by fun_prop))) fun r hr _ => by
      simp only [Law.ex_pure, ex_signs_sgn, clip_of_abs_le (hr y)]

/-- An average of predictors, however many, is no larger than one of them. -/
theorem mix [Nonempty D] (μ : Law Ω) {Φ : Ω → (D → ℝ) → X → ℝ} (h : ∀ ω, Predictor s (Φ ω)) :
    Predictor s fun r x => μ.ex fun ω => Φ ω r x := by
  choose C small mean using fun ω => (h ω).exists_circuits
  refine of_coins (μ.bind C) (·.1) (fun c z => sgn (c.2 z)) (by simp) (fun c hc => ?_)
    fun r hr x => μ.ex_congr fun ω => mean ω r hr x
  obtain ⟨ω, -, hc⟩ := Law.mem_support_bind.1 hc
  exact .sgn (small ω c hc)

/-- Two predictors are run independently, each on its own queries. -/
theorem mul (hΦ : Predictor s Φ) (hΨ : Predictor t Ψ) : Predictor (s + t + 1) fun r x => Φ r x * Ψ r x := by
  obtain ⟨Q, _, C, few, small, mean⟩ := hΦ
  obtain ⟨Q', _, C', few', small', mean'⟩ := hΨ
  refine of_coins (C.prod C') (fun c => Sum.elim c.1.1 c.2.1)
    (fun c z => c.1.2 (fun q => z.1 (.inl q), z.2) * c.2.2 (fun q => z.1 (.inr q), z.2))
    (by rw [Fintype.card_sum]; omega) (fun c hc => ?_) fun r hr x => ?_
  · obtain ⟨h₁, h₂⟩ := Law.mem_support_prod.1 hc
    exact (tossable_rewire (small _ h₁) (by fun_prop)).mul (tossable_rewire (small' _ h₂) (by fun_prop))
  · rw [mean r hr, mean' r hr, ← Law.ex_prod_mul]
    refine Law.ex_congr _ fun c => ?_
    unfold signs
    rw [Law.pi_sumElim, ← Law.ex_prod_mul]
    rfl

end Predictor

/-- A product of independent signs is a sign whose mean is the product of their means. -/
private theorem signs_bind_prod {Q ι : Type} [Fintype Q] [Fintype ι] {m : Q × ι → ℝ} (hm : ∀ k, |m k| ≤ 1) :
    ((signs m).bind fun a => signs fun q => ∏ i, sgn (a (q, i))) = signs fun q => ∏ i, m (q, i) := by
  rw [signs, Law.pi_uncurry, Law.map_bind]
  refine (pi_bind_signs (fun q => signs fun i => m (q, i)) (m := fun _ a => ∏ i, sgn (a i))
    fun _ _ _ => by simp [abs_prod]).trans (congrArg _ (funext fun q => ?_))
  refine (Law.ex_pi_prod (fun i => randomSign (m (q, i))) fun _ => sgn).trans ?_
  simp only [ex_randomSign_sgn, clip_of_abs_le (hm _)]

/-- A query to a product of `t` copies of the score is answered with `t` queries to the score. -/
theorem Predictor.of_copies (t : ℕ) : ∃ K : ℕ, ∀ (A X : Type) [Bits X] (Z : ℕ), 2 ≤ Z →
    ∀ Φ : ((Fin t × A → Bool) → ℝ) → X → ℝ, Predictor Z Φ → Predictor (Z ^ K) fun r => Φ (copies t r) := by
  apply Exists.intro
  rintro A X _ Z hZ Φ ⟨Q, _, C, few, small, mean⟩
  apply mono
  · apply of_coins (s := Fintype.card (Q × Fin t) + _) C (fun c (k : Q × Fin t) v => c.1 k.1 (k.2, v))
      (fun c z => (signs fun q => ∏ i, sgn (z.1 (q, i))).ex fun answers => c.2 (answers, z.2)) (Nat.le_add_right _ _)
    · intro c hc
      apply Tossable.mono _ (Nat.le_add_left _ _)
      easy_rules [(small c hc).call]
    · refine fun r hr x => (mean _ (abs_copies_le t hr) x).trans (C.ex_congr fun c => ?_)
      exact congrArg (Law.ex · fun answers => c.2 (answers, x))
        (signs_bind_prod (m := fun k : Q × Fin t => r fun v => c.1 k.1 (k.2, v)) fun _ => hr _).symm
  · poly_size

end CliqueToHypergraph
