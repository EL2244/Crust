import TraceSeedLevel
import PolyMultipliers.CompilerFacts
/-! Folds that meet the hypotheses of rowTrace_small and rowTrace_large, and refutations of the product form
without independent weights. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets.Weights
section
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

lemma stay' {R : Type} [Fintype R] {n : ℕ} {c : R → F} {b : R → Fin n → Bool} {l : R → F}
    (hl : ∑ i, l i • (MvPolynomial.C (c i) * eqP F (b i)) ≠ 0) :
    (sc Unit (0 + (1 : ℕ) * (1 : ℕ) / #(univ : Finset F)) n c b).RBR fun y => ∑ i, l i * y i ≠ 0 :=
  (Folds.inv (good := fun _ => True) (fun n v => ∀ l' ∈ ({l} : Finset (R → F)), ∑ i, l' i • v i ≠ 0)
    (fun n v δ hδ hi => by simpa using keep _ hδ hi) (folds_eq Unit 0 1 n c b)
    (Proto.rbr_of_forall (fun _ => trivial) _) (by simpa using hl)).mono fun o ho e => ho.2 l (by simp) (by
      simp only [MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sum, id, e, map_zero])

/-- Folds by eq are sound for fixed arrays, at 1/|F| a round, for the relation "the array is f₀". -/
theorem s1 {R : Type} [Fintype R] {n₁ n₂ H : ℕ} (e : R ≃ (Fin n₁ → Bool) × Fin 3) (v : Basis (Fin 3) B F)
    (f₀ : Table B (R × (Fin n₂ → Bool)) H) :
    S1 (· = f₀) (seq (sc Unit (0 + (1 : ℕ) * (1 : ℕ) / #(univ : Finset F)) n₁ (fun i => v (e i).2) fun i => (e i).1)
      fun _ => sc Unit (0 + (1 : ℕ) * (1 : ℕ) / #(univ : Finset F)) n₂ 1 id) (fun o j => o.1 j.1 * o.2 j.2)
      fun o => {PolyMultLevels.fold (fun j => o.1 j.1 * o.2 j.2) fun j => (f₀ j : B[X])} := by
  intro f hf
  obtain ⟨⟨i₀, u₀⟩, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨m, hm⟩ : ∃ m, ((f (i₀, u₀) : B[X]) - f₀ (i₀, u₀)).coeff m ≠ 0 := not_forall.1 fun h =>
    hj (Subtype.ext (sub_eq_zero.1 (Polynomial.ext h)))
  let d : R → (Fin n₂ → Bool) → B := fun i u => ((f (i, u) : B[X]) - f₀ (i, u)).coeff m
  refine rbr_seq.2 ((stay' (l := fun i => algebraMap B F (d i u₀)) fun h => hm ?_).mono fun o ho =>
    (stay' (l := fun u => ∑ i, algebraMap B F (d i u) * o i) fun h => ho ?_).mono fun o' ho' h1 => ho' ?_)
  · refine Fintype.linearIndependent_iff.1 ((eqP_indep v.linearIndependent).comp e e.injective)
      (fun i => d i u₀) ?_ i₀
    simpa only [algebraMap_smul, Function.comp] using h
  · refine Fintype.linearIndependent_iff.1 (eqP_indep' (F := F))
      (fun u => ∑ i, algebraMap B F (d i u) * o i) ?_ u₀
    simpa only [Pi.one_apply, map_one, one_mul, id] using h
  · have h2 := sub_eq_zero.2 (congrArg (coeff · m) (Set.mem_singleton_iff.1 h1))
    simp only [fold_coeff, ← sum_sub_distrib, ← mul_sub, ← map_sub, ← coeff_sub, Fintype.sum_prod_type] at h2
    rw [← h2, sum_comm]
    simp only [sum_mul, d]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).trans (mul_comm _ _)

/-- The two hypotheses on folds hold for the same rounds. -/
theorem folds {R : Type} [Fintype R] {n₁ n₂ : ℕ} (e : R ≃ (Fin n₁ → Bool) × Fin 3) (v : Basis (Fin 3) B F)
    (ε : ℝ≥0) (a a' : ℕ) :
    (∃ π', Folds a id (sc Unit ε n₁ (fun i => v (e i).2) fun i => (e i).1) π' n₁
      fun i => .C (v (e i).2) * eqP F (e i).1) ∧
    ∃ π', Folds a' id (sc Unit ε n₂ (1 : (Fin n₂ → Bool) → F) id) π' n₂ (eqP F) :=
  ⟨⟨_, folds_eq Unit ε a n₁ _ _⟩, _, by simpa using folds_eq (F := F) Unit ε a' n₂ 1 id⟩
end

lemma pick {α : Type} [Fintype α] [Nonempty α] {bad : α → Prop} {ε : ℝ} (h : Pr bad ≤ ε) (h1 : ε < 1) :
    ∃ c, ¬ bad c := by
  by_contra hn
  have : Pr bad = 1 := by
    unfold Pr
    rw [filter_true_of_mem fun a _ => not_not.1 fun h => hn ⟨a, h⟩, card_univ]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  linarith

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Finite B] {Dom : Finset B}
  (σ : Split B B (Fin 1) 1) {Z : Finset F} (A : Solver (1 * 1) 0 Dom Unit Unit) (pr : Projection B 1)

/-- The product form with μ = H = 1, r = r' = 0, n = 7, Θ = 6, A = 8, the zero multiplier, one point, the trivial
relation, the column weight 1 and the row weight y. -/
def Claim (y : F) : Prop :=
  (compile (K := B) (s := 1) Set.univ 0 (fun (_ : Unit) _ _ => 0) 1 (fun _ (_ : Unit) =>
    second (seq (.done ()) fun _ => .done ()) (fun _ => Set.univ) 1 ((4495 : ℕ) / #Z) Z (1 * 1 + 2 * 1)
      (fun (_ : Unit × Unit) ζ p => ∑ u, (1 : F) * aeval ζ (σ.cmp p u)) fun _ ζ _ => aeval σ.sg (rep B ζ y))
    ((6 / 7) ^ 1) (fun x : Fin 1 → Dom => Set.range x) (extract σ A pr 8)).Knowledge fun _ _ => True

/-- With a nonzero weight it is an instance of compiled_knowledge_sound_prod. -/
theorem with_indep (hn : #Dom = 7) (h3 : finrank B F = 3) (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) {y : F} (hy : y ≠ 0) :
    Claim σ (Z := Z) A pr y :=
  compiled_knowledge_sound_prod (Θ := 6) (r' := 0) (a := 1) σ A pr one_pos
    (π₁ := fun _ => .done ()) (π₂ := fun _ _ => .done ()) (y₁ := fun _ _ => y) (y₂ := fun _ _ => 1)
    (fun _ _ _ => (Pr_false fun _ h => h fun _ _ S _ hS => absurd (hS.trans (card_le_univ S)) (by simp [hn])).le)
    (fun _ _ h => (h trivial).elim)
    (fun _ => .start (@linearIndependent_unique_iff _ _ _ _ _ _ _ _ _ ⟨⟨((), ())⟩, fun _ => rfl⟩ |>.2
      (by simpa using hy)) (.done ()))
    (fun _ _ => .start (linearIndependent_unique_iff.2 (by simp)) (.done ()))
    (by simpa [hn] using lastRound_independent (Dom := Dom) 1 6) (by norm_num) rfl (by norm_num) h3 hZ
    (by decide) (by decide) (by norm_num) (by norm_num)

/-- With the weight zero, which is not independent, it is false: the row X is accepted and does not decode. -/
theorem needs_indep (hn : #Dom = 7) (h3 : finrank B F = 3) (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (hc : 4495 < #Z) :
    ¬ Claim σ (Z := Z) A pr 0 := fun hk => by
  have := Module.finite_of_finrank_eq_succ h3
  have : Nonempty Z := (card_pos.1 (by omega)).to_subtype
  have : Nonempty Dom := (card_pos.1 (by omega)).to_subtype
  obtain ⟨bad, b1, b2⟩ := hk (⟨0, trivial⟩, fun _ _ x => x)
  obtain ⟨χ, hχ⟩ := pick b1 (by norm_num)
  obtain ⟨bad, b1, b3⟩ := b2 χ hχ 0 () 0
  obtain ⟨ζ, hζ⟩ := pick b1 (by
    push_cast; rw [div_lt_one (by exact_mod_cast (by omega : 0 < #Z))]; exact_mod_cast hc)
  obtain ⟨bad, b1, b4⟩ := b3 ζ hζ 0
  obtain ⟨q, hq⟩ := pick b1 (by push_cast; norm_num)
  have hS : agree (0 : Fin 1 → Unit → Dom → B) (fun (_ _ : Unit) (x : Dom) => (x : B)) (fun _ _ => 0)
      (fun a c => ((0 : Fin 1 → Unit → degreeLT B 1) a c : B[X])) = univ := by
    ext x; simp [agree]
  have hr : rep B ζ.1 (0 : F) = 0 := by
    simpa using rep_unique (q := 0) (hZ ζ ζ.2) (by simp)
  obtain ⟨w, hw, -⟩ := b4 q hq ⟨⟨trivial, by
    have : σ.cmp 0 = 0 := by simpa [Split.asm] using σ.cmp_asm 0
    simp [this]⟩, fun x _ => ⟨hS.ge (mem_univ x), by
    rintro E rfl
    rw [atPoint_linEq]; simp [hr]⟩⟩
  change w ∈ extract σ A pr 8 _ (agree _ _ _ _) at hw
  rw [hS, extract, if_neg (by simp [hn]), decode, dif_neg] at hw
  · cases hw
  rintro ⟨f, hf⟩
  have h1 := hf ((), ())
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset Dom)) fun x => ev (f ((), ()) : B[X]) x ≠ x
  have h3 : #{x : Dom | ¬ ev (f ((), ()) : B[X]) x ≠ x} ≤ 1 := card_le_one.2 fun a ha b hb => by
    have e := eq_C_of_degree_le_zero (Order.le_of_lt_succ (mem_degreeLT.1 (f ((), ())).2))
    simp only [mem_filter, mem_univ, true_and, not_not] at ha hb
    rw [e, ev_C] at ha hb
    exact Subtype.ext (ha.symm.trans hb)
  simp only [card_univ, Fintype.card_coe, hn] at h1 h2
  omega

/-- Column weights (1, u), independent over B only; row weights (1, u); μ = 2, H = 1, r = r' = 0, n = 14, Θ = 13,
A = 15. Every other hypothesis of compiled_knowledge_sound_prod holds as in with_indep. The rows X³, -X² are
accepted for every ζ with u ∈ B + Bζ, and do not decode. -/
theorem needs_indep_over_F (σ : Split B B (Fin 2) 2) (hσ : σ.sg = X ^ 2)
    (hb : ∀ i, (σ.b i : B[X]) = X ^ (i : ℕ)) (A : Solver (2 * 1) 0 Dom (Fin 2) Unit) (hn : #Dom = 14)
    (h3 : finrank B F = 3) (u : F) (hZ : ∀ ζ ∈ Z, IsGenerator B ζ ∧ ∃ a b : B, aeval ζ (C a + C b * X) = u)
    (hc : 4495 < #Z) :
    ¬ (compile (K := B) (s := 1) Set.univ 0 (fun (_ : Unit) _ _ => 0) 1 (fun _ (_ : Unit) =>
      second (seq (.done ()) fun _ => .done ()) (fun _ => Set.univ) 1 ((4495 : ℕ) / #Z) Z (2 * 1 + 2 * 2)
        (fun (_ : Unit × Unit) ζ p => ∑ i, ![1, u] i * aeval ζ (σ.cmp p i))
        fun _ ζ (i : Fin 2 × Unit) => aeval σ.sg (rep B ζ (![1, u] i.1)))
      ((13 / 14) ^ 1) (fun x : Fin 1 → Dom => Set.range x) (extract σ A pr 15)).Knowledge
      fun _ _ => True := fun hk => by
  have := Module.finite_of_finrank_eq_succ h3
  have : Nonempty Z := (card_pos.1 (by omega)).to_subtype
  have : Nonempty Dom := (card_pos.1 (by omega)).to_subtype
  obtain ⟨bad, b1, b2⟩ := hk (⟨0, trivial⟩, fun i _ x => ![(x : B) ^ 3, -x ^ 2] i)
  obtain ⟨χ, hχ⟩ := pick b1 (by norm_num)
  obtain ⟨bad, b1, b3⟩ := b2 χ hχ 0 () 0
  obtain ⟨ζ, hζ⟩ := pick b1 (by
    push_cast; rw [div_lt_one (by exact_mod_cast (by omega : 0 < #Z))]; exact_mod_cast hc)
  obtain ⟨hg, a, b, hu⟩ := hZ ζ ζ.2
  have r1 : rep B ζ.1 (1 : F) = 1 := by simpa using rep_unique (q := 1) hg (by simp [h3])
  have r2 : rep B ζ.1 u = C a + C b * X := hu ▸ rep_unique hg (by
    rw [h3]; exact lt_of_le_of_lt (b := 1) (by compute_degree) (by norm_num))
  obtain ⟨bad, b1, b4⟩ := b3 ζ hζ ⟨σ.asm ![-((C a + C b * X) * X), X], mem_degreeLT.2
    (σ.asm_deg (H := 3) fun i => by
      fin_cases i
      · exact lt_of_le_of_lt (b := 2) (by simp only [Fin.zero_eta, Matrix.cons_val_zero]; compute_degree)
          (by norm_num)
      · simp)⟩
  obtain ⟨q, hq⟩ := pick b1 (by push_cast; norm_num)
  have hS : agree (0 : Fin 1 → Unit → Dom → B) (fun (i : Fin 2) (_ : Unit) (x : Dom) => ![(x : B) ^ 3, -x ^ 2] i)
      (fun _ _ => 0) (fun a c => ((0 : Fin 1 → Unit → degreeLT B 1) a c : B[X])) = univ := by
    ext x; simp [agree]
  obtain ⟨w, hw, -⟩ := b4 q hq ⟨⟨trivial, by
    simp only [σ.cmp_asm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_mul, hu]
    simp⟩, fun x _ => ⟨hS.ge (mem_univ x), by
    rintro E rfl
    rw [atPoint_linEq]
    simp [Fintype.sum_prod_type, r1, r2, Split.asm, hb, hσ, ev]
    ring⟩⟩
  change w ∈ extract σ A pr 15 _ (agree _ _ _ _) at hw
  rw [hS, extract, if_neg (by simp [hn]), decode, dif_neg] at hw
  · cases hw
  rintro ⟨f, hf⟩
  have h1 : #{x : Dom | ev (f (0, ()) : B[X]) x ≠ (x : B) ^ 3} ≤ 6 := by
    convert hf (0, ()) using 1
    · congr
    · simp [hn]
  have hd := mem_degreeLT.1 (f (0, ())).2
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset Dom))
    fun x => ev (f (0, ()) : B[X]) x ≠ (x : B) ^ 3
  have h4 : #{x : Dom | ¬ ev (f (0, ()) : B[X]) x ≠ (x : B) ^ 3} ≤ 3 := not_lt.1 fun h => by
    have e := eq_zero_of_ev (S := {x : Dom | ¬ ev (f (0, ()) : B[X]) x ≠ (x : B) ^ 3})
      (P := X ^ 3 - (f (0, ()) : B[X])) (deg_lt_mono (n := 4) (deg_sub_lt (by simp; norm_cast)
        (deg_lt_mono hd (by norm_num))) h) fun x hx => by
      have := not_not.1 (mem_filter.1 hx).2
      simp only [ev, eval_sub, eval_pow, eval_X] at this ⊢
      rw [this]; simp
    rw [← sub_eq_zero.1 e, degree_X_pow] at hd
    norm_cast at hd
  simp only [card_univ, Fintype.card_coe, hn] at h2
  omega
#print axioms needs_indep_over_F
#print axioms s1
#print axioms folds
#print axioms with_indep
#print axioms needs_indep
end ShortAgreementSets.Weights
