import OptimalRounds.General.Closeness

/-!
# A small separation distance gives security against adaptive queries (Remark 7.2)

This is the H-coefficient argument. Whatever an attacker has seen after `t` queries is a set of at most `t` pairs of an
input and an output. The cipher agrees with such a set with at least `1 - ε` times the probability that a uniform
permutation does. So each of the attacker's two verdicts keeps at least `1 - ε` of its probability.
-/

noncomputable section
namespace OptimalRounds
open Equiv Finset Function AESIndependence Cryptography

variable {V : Type} {t : ℕ} {E : Law (V → V)} {ε : ℝ}

/-- `e` maps the first entry of each pair to the second. -/
def Agrees (pairs : Finset (V × V)) (e : V → V) : Prop := ∀ p ∈ pairs, e p.1 = p.2

/-- The oracle for `e` and its inverse. -/
def twoWays [Nonempty V] (e : V → V) (q : Bool × V) : V := if q.1 then e q.2 else invFun e q.2

/-- The pair of an input and an output that the answer to a query reveals. -/
def revealed (q : Bool × V) (answer : V) : V × V := if q.1 then (q.2, answer) else (answer, q.2)

theorem twoWays_eq_iff [Nonempty V] {e : V → V} (he : Bijective e) (q : Bool × V) (answer : V) :
    twoWays e q = answer ↔ e (revealed q answer).1 = (revealed q answer).2 := by
  obtain ⟨_ | _, v⟩ := q
  · show invFun e v = answer ↔ e answer = v
    rw [← he.injective.eq_iff, invFun_eq (he.surjective v), eq_comm]
  · exact Iff.rfl

theorem twoWays_perm [Nonempty V] (π : Perm V) : twoWays π = bothWays π := by
  ext ⟨forward, v⟩
  rw [twoWays_eq_iff π.bijective]
  cases forward <;> simp [revealed, bothWays]

variable [Fintype V]

/-- Every event about the outputs on `t` distinct inputs keeps `1 - ε` of its ideal probability. -/
theorem SeparationAtMost.pr_outputs (h : SeparationAtMost E t ε) {x : Fin t → V} (hx : Injective x)
    (event : (Fin t → V) → Prop) :
    (1 - ε) * ((uniformPermutation V).pr fun e => event (e ∘ x)) ≤ E.pr fun e => event (e ∘ x) := by
  classical
  rw [← Law.pr_map _ (· ∘ x), ← Law.pr_map _ (· ∘ x), Law.pr_eq_sum, Law.pr_eq_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sends_eq_mass, ← sends_eq_mass]
  by_cases hy : Injective y
  · exact h x y hx hy
  · rw [uniformPermutation, (isRandomPerm_law Equiv.bijective).sends_eq_zero (by tauto), mul_zero]
    exact Law.pr_nonneg _ _

theorem SeparationAtMost.pr_agrees (h : SeparationAtMost E t ε) (ht : t ≤ Fintype.card V) {pairs : Finset (V × V)}
    (few : #pairs ≤ t) : (1 - ε) * (uniformPermutation V).pr (Agrees pairs) ≤ E.pr (Agrees pairs) := by
  classical
  obtain ⟨inputs, covers, rfl⟩ := exists_superset_card_eq ((card_image_le (f := Prod.fst)).trans few) ht
  let x : Fin #inputs → V := fun i => inputs.equivFin.symm i
  have determined : Agrees pairs = fun e => ∀ i, ∀ p ∈ pairs, x i = p.1 → (e ∘ x) i = p.2 := by
    refine funext fun e => propext ⟨fun agrees i p hp hi => (congrArg e hi).trans (agrees p hp), fun agrees p hp => ?_⟩
    simpa [x] using agrees (inputs.equivFin ⟨p.1, covers (mem_image_of_mem _ hp)⟩) p hp
  rw [determined]
  exact h.pr_outputs (x := x) (Subtype.val_injective.comp (Equiv.injective _))
    fun y => ∀ i, ∀ p ∈ pairs, x i = p.1 → y i = p.2

variable [Nonempty V]

/-- The same holds for the verdict of an attacker who knows some pairs already and has `left` queries left. -/
theorem SeparationAtMost.pr_verdict (h : SeparationAtMost E t ε) (hE : IsRandomPerm E) (ht : t ≤ Fintype.card V)
    (D : QueryAlg (Bool × V) V Bool) (verdict : Bool) {left : ℕ} (hD : D.AtMost left) (known : Finset (V × V))
    (few : #known + left ≤ t) :
    (1 - ε) * ((uniformPermutation V).pr fun e => Agrees known e ∧ D.run (twoWays e) = verdict) ≤
      E.pr fun e => Agrees known e ∧ D.run (twoWays e) = verdict := by
  classical
  induction D generalizing left known with
  | ret output =>
    by_cases same : output = verdict
    · simpa only [QueryAlg.run, same, and_true] using h.pr_agrees ht (pairs := known) (by omega)
    · simp only [QueryAlg.run, same, and_false, Law.pr_false, mul_zero, le_rfl]
  | ask q next ih =>
    obtain _ | left := left
    · exact hD.elim
    have by_answer (μ : Law (V → V)) (hμ : IsRandomPerm μ) :
        (μ.pr fun e => Agrees known e ∧ (QueryAlg.ask q next).run (twoWays e) = verdict) = ∑ answer,
          μ.pr fun e => Agrees (insert (revealed q answer) known) e ∧ (next answer).run (twoWays e) = verdict := by
      rw [μ.pr_eq_sum_fiber _ (twoWays · q)]
      refine sum_congr rfl fun answer _ => μ.pr_congr_support fun e he => ?_
      rw [Agrees, Agrees, forall_mem_insert, ← twoWays_eq_iff (hμ e he), and_assoc]
      exact and_congr_right fun answers => by rw [QueryAlg.run, answers]
    rw [by_answer E hE, by_answer (uniformPermutation V) (isRandomPerm_law Equiv.bijective), mul_sum]
    exact sum_le_sum fun answer _ =>
      ih answer (hD answer) _ (by have := card_insert_le (revealed q answer) known; omega)

/-- **Remark 7.2.** -/
theorem SeparationAtMost.resistsQueries (h : SeparationAtMost E t ε) (hE : IsRandomPerm E)
    (ht : t ≤ Fintype.card V) : ResistsQueries E t ε := by
  intro D hD
  have ideal : idealPermutation V = (uniformPermutation V).map twoWays := by
    simp only [uniformPermutation, law_map, twoWays_perm, idealPermutation]
  have accept := h.pr_verdict hE ht D true hD ∅ (by simp)
  have reject := h.pr_verdict hE ht D false hD ∅ (by simp)
  have nothing (e : V → V) : Agrees ∅ e := by simp [Agrees]
  simp only [nothing, true_and, ← Bool.not_eq_true, Law.pr_not] at accept reject
  rw [ideal]
  show |(E.pr fun e => D.run (twoWays e) = true) - (uniformPermutation V).pr fun e => D.run (twoWays e) = true| ≤ ε
  have nonneg := (uniformPermutation V).pr_nonneg fun e => D.run (twoWays e) = true
  have le_one := (uniformPermutation V).pr_le_one fun e => D.run (twoWays e) = true
  have : 0 ≤ ε := by linarith
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The same conclusion, for a cipher that is given as a family of permutations. -/
theorem queryIndist_of_pointwise {K : Type} [Finite K] [Nonempty K] {e : K → Perm V}
    (h : PointwiseClose (law fun k => ⇑(e k)) t ε) (ht : t ≤ Fintype.card V) :
    QueryIndist t ε (law fun k => bothWays (e k)) (idealPermutation V) := by
  have : QueryIndist t ε ((law fun k => ⇑(e k)).map twoWays) (idealPermutation V) :=
    (separation_of_pointwise h).resistsQueries (isRandomPerm_law fun k => (e k).bijective) ht
  simpa only [law_map, twoWays_perm] using this

/-! ## Queries that are fixed in advance -/

theorem exists_nonadaptive {Q R : Type} : ∀ {t : ℕ} (queries : Fin t → Q) (test : (Fin t → R) → Bool),
    ∃ D : QueryAlg Q R Bool, D.AtMost t ∧ ∀ O, D.run O = test (O ∘ queries)
  | 0, _, test => ⟨.ret (test Fin.elim0), trivial, fun _ => congrArg test (Subsingleton.elim _ _)⟩
  | t + 1, queries, test => by
    choose next few runs using fun r => exists_nonadaptive (Fin.tail queries) fun rest => test (Fin.cons r rest)
    exact ⟨.ask (queries 0) next, few, fun O => (runs _ O).trans (congrArg test (Fin.cons_self_tail (O ∘ queries)))⟩

/-- In the other direction, an attacker can run any test on the outputs of `t` fixed inputs. -/
theorem ResistsQueries.statisticallyClose (h : ResistsQueries E t ε) : StatisticallyClose E t ε := fun x _ event => by
  classical
  obtain ⟨D, few, runs⟩ := exists_nonadaptive (fun i => (true, x i)) fun y => decide (event y)
  simpa [QueryAlg.advantage, runs, idealPermutation, uniformPermutation, Law.pr_map, pr_law, bothWays, comp_def]
    using h D few

end OptimalRounds
