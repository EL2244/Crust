import ShannonKEM.Quantum.Reprogramming.Neighbors
/-!
# Changing an oracle at unpredictable inputs

If each fixed query is affected with probability at most `p`, the squared distance between the two runs
is of the order `p (N + q Q)`. This is the case of a world that has a single neighbor.
-/
noncomputable section
namespace ShannonKEM.KEM.Reprogramming
open Classical
variable {I : QuantumInterface} {Ω α In : Type} {p q : Prop}

/-- The indicator of `p`. -/
def oneIf (p : Prop) : ℝ := if p then 1 else 0

theorem oneIf_nonneg (p : Prop) : 0 ≤ oneIf p := by unfold oneIf; split_ifs <;> norm_num

theorem oneIf_le_one (p : Prop) : oneIf p ≤ 1 := by unfold oneIf; split_ifs <;> norm_num

theorem oneIf_pos (h : p) : oneIf p = 1 := ite_eq_left h

theorem oneIf_neg (h : ¬ p) : oneIf p = 0 := ite_eq_right h

theorem oneIf_mono (h : p → q) : oneIf p ≤ oneIf q := by
  by_cases hp : p
  · rw [oneIf_pos hp, oneIf_pos (h hp)]
  · exact (oneIf_neg hp).trans_le (oneIf_nonneg q)

theorem ex_oneIf (μ : Law α) (A : α → Prop) : μ.ex (fun a => oneIf (A a)) = μ.pr A := rfl

theorem oneIf_exists_le [Fintype α] (A : α → Prop) : oneIf (∃ a, A a) ≤ ∑ a, oneIf (A a) := by
  by_cases h : ∃ a, A a
  · exact (oneIf_mono fun _ => h.choose_spec).trans (Finset.single_le_sum (f := fun a => oneIf (A a))
      (fun _ _ => oneIf_nonneg _) (Finset.mem_univ _))
  · exact (oneIf_neg h).trans_le (Finset.sum_nonneg fun _ _ => oneIf_nonneg _)

theorem sum_oneIf_le_one [Fintype α] {A : α → Prop} (h : ∀ a b, A a → A b → a = b) :
    ∑ a, oneIf (A a) ≤ 1 := by
  by_cases ex : ∃ a, A a
  · obtain ⟨a, ha⟩ := ex
    rw [Finset.sum_eq_single a (fun b _ ne => oneIf_neg fun hb => ne (h b a hb ha)) (by simp)]
    exact oneIf_le_one _
  · rw [Finset.sum_eq_zero fun a _ => oneIf_neg fun ha => ex ⟨a, ha⟩]
    exact zero_le_one

/-- An event with at most one outcome. -/
theorem pr_le_of_unique [Fintype α] [Nonempty α] {A : α → Prop} (h : ∀ a b, A a → A b → a = b) :
    (unif α).pr A ≤ 1 / Fintype.card α := by
  rw [← ex_oneIf, ex_unif]
  exact div_le_div_of_nonneg_right (sum_oneIf_le_one h) (Nat.cast_nonneg _)

theorem pr_bits_le {n : ℕ} {A : Bits (Fin n) → Prop} (h : ∀ a b, A a → A b → a = b) :
    (unif (Bits (Fin n))).pr A ≤ 1 / 2 ^ n := (pr_le_of_unique h).trans_eq (by simp)

/-- An event that requires `p`. -/
theorem pr_le_oneIf_mul {μ : Law α} {A : α → Prop} {c : ℝ} (needs : ∀ a, A a → p) (h : μ.pr A ≤ c) :
    μ.pr A ≤ c * oneIf p := by
  by_cases hp : p
  · rwa [oneIf_pos hp, mul_one]
  · rw [oneIf_neg hp, mul_zero, μ.pr_eq_zero fun a ha => hp (needs a ha)]

variable {ν : Law Ω} {A B : Ω → Prop} {σ σ' c : ℝ} {w : Ω → ℝ}

theorem Rare.of_pr (hc : 0 < c) (large : ∀ ω, A ω → c ≤ w ω) (h : ν.pr A ≤ σ * c) : Rare ν A σ w :=
  ⟨fun ω => oneIf (A ω) / c, fun _ => div_nonneg (oneIf_nonneg _) hc.le,
    by rwa [ν.ex_div_const, div_le_iff₀ hc],
    fun ω hω => by
      show 1 ≤ oneIf (A ω) / c * w ω
      rw [oneIf_pos hω, div_mul_eq_mul_div, one_mul, one_le_div hc]
      exact large ω hω⟩

theorem Rare.or (hw : ∀ ω, 0 ≤ w ω) (hA : Rare ν A σ w) (hB : Rare ν B σ' w) :
    Rare ν (fun ω => A ω ∨ B ω) (σ + σ') w := by
  obtain ⟨a, a0, a1, a2⟩ := hA
  obtain ⟨b, b0, b1, b2⟩ := hB
  refine ⟨fun ω => a ω + b ω, fun ω => add_nonneg (a0 ω) (b0 ω),
    (ν.ex_add a b).trans_le (add_le_add a1 b1), fun ω h => ?_⟩
  rw [add_mul]
  exact h.elim (fun h => le_add_of_le_of_nonneg (a2 ω h) (mul_nonneg (b0 ω) (hw ω)))
    fun h => le_add_of_nonneg_of_le (mul_nonneg (a0 ω) (hw ω)) (b2 ω h)

theorem one_neighbor (O₁ O₀ : I.Oracles) :
    Neighbors (Law.pure ()) O₁ (fun _ => O₀) (fun _ _ => False) 1 (fun k x => oneIf (O₀ k x ≠ O₁ k x))
      fun _ k x => oneIf (O₀ k x ≠ O₁ k x) where
  pos := one_pos
  σ_nonneg _ _ := oneIf_nonneg _
  w_nonneg _ _ _ := oneIf_nonneg _
  single _ _ := .of_pr one_pos (fun _ h => (oneIf_pos (h.resolve_left id)).ge)
    ((oneIf_mono fun h => Or.resolve_left h id).trans_eq (mul_one _).symm)
  layer _ _ := .of_pr one_pos (fun _ h => (oneIf_pos h).ge.trans (oneIf_exists_le _))
    ((le_min (oneIf_le_one _) (oneIf_exists_le _)).trans_eq (mul_one _).symm)

/-- **Reprogramming at unpredictable inputs.** -/
theorem similar_of_unpredictable {E : QuantumProgram I In Unit} {r : Resources} (hE : E.Within r)
    (layers : I.hashLayers = 194) (pos : 0 < I.cost I.hash) (cheapest : ∀ k, I.cost I.hash ≤ I.cost k)
    (O : I.Oracles) (μ : Law α) (O' : α → I.Oracles) (x : Bits In) {p : ℝ} (hp : 0 ≤ p)
    (unpredictable : ∀ k q, μ.pr (fun a => O k q ≠ O' a k q) ≤ p) :
    Similar (624 * p * (r.asked / I.cost I.hash + min r.queries (r.depth / 194) * r.queries))
      (μ.ex fun a => E.accepts (O' a) x) (E.accepts O x) := by
  have all := Similar.ex μ fun a => (one_neighbor (O' a) O).similar E x le_rfl
  simp only [Law.ex_pure, μ.ex_const, E.ex_load, μ.ex_add, ex_oneIf] at all
  have h : (0 : ℝ) < I.cost I.hash := Nat.cast_pos.2 pos
  refine all.mono ((E.load_mono O x (ω' := fun k _ => 2 * p / I.cost I.hash * I.cost k)
    (by positivity) fun k q => ?_).trans ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (cheapest k)) (by positivity))
    rw [div_mul_cancel₀ _ h.ne']
    linarith [unpredictable k q]
  rw [E.load_const_mul, E.load_cost]
  have some : min 1 _ ≤ E.queryDepth := (queryLayers_le_queries E.instructions 0).1
  have hN := div_le_div_of_nonneg_right hE.asked h.le
  have hQ := hE.queries
  have hq := hE.queryDepth_le layers
  generalize (E.instructions.map Instruction.askedCost).sum = N at *
  generalize (E.instructions.map Instruction.queryCount).sum = Q at *
  have few : (Q : ℝ) ≤ E.queryDepth * Q := by
    rcases Nat.eq_zero_or_pos Q with rfl | _
    · simp
    · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))
  have product := mul_le_mul hq hQ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hq)
  have N0 : (0 : ℝ) ≤ N / I.cost I.hash := by positivity
  calc _ = p * (9 * (N / I.cost I.hash) + 16 * Q + 608 * (E.queryDepth * Q)) := by field_simp; ring
    _ ≤ p * (624 * (r.asked / I.cost I.hash + min r.queries (r.depth / 194) * r.queries)) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    _ = _ := by ring

/-- The same if the unchanged oracles and the input depend on random data `d`, given which the change
is still unpredictable. -/
theorem similar_of_unpredictable_given {β : Type} {E : QuantumProgram I In Unit} {r : Resources}
    (hE : E.Within r) (layers : I.hashLayers = 194) (pos : 0 < I.cost I.hash)
    (cheapest : ∀ k, I.cost I.hash ≤ I.cost k) (μ : Law α) (d : α → β) (O : β → I.Oracles)
    (O' : α → I.Oracles) (x : β → Bits In) {p : ℝ} (hp : 0 ≤ p)
    (unpredictable : ∀ b k q, μ.pr (fun a => d a = b ∧ O b k q ≠ O' a k q) ≤ p * μ.pr (d · = b)) :
    Similar (624 * p * (r.asked / I.cost I.hash + min r.queries (r.depth / 194) * r.queries))
      (μ.ex fun a => E.accepts (O' a) (x (d a))) (μ.ex fun a => E.accepts (O (d a)) (x (d a))) := by
  intro u v hu hv
  have := (μ.map d).const_le_ex_support fun b hb =>
    have occurs : 0 < μ.pr (d · = b) := Law.mass_pos hb
    similar_of_unpredictable hE layers pos cheapest (O b) (μ.cond (d · = b)) O' (x b) hp
      (fun k q => by rw [Law.pr_cond occurs, div_le_iff₀ occurs]; exact unpredictable b k q) u v hu hv
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul _ (_ - _)] at this
  rwa [μ.ex_ex_cond d fun b a => E.accepts (O' a) (x b)] at this

end ShannonKEM.KEM.Reprogramming
