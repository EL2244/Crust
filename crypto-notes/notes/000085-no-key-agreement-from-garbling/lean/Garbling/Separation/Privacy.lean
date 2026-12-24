import Garbling.Separation.Collisions
import Garbling.Separation.Format
import Garbling.Separation.Seeds

/-!
# A garbled pair shows only its output, given any `K` facts (Step 1 of Lemma 7.4)

In the game `G(y)` the adversary receives a uniform garbled pair, whose entry in the table is set to `y`. It can tell
this from a real garbling with output `y` only by finding the seed or an unused label. This covers `Reveal`, which needs
a second garbled input.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Function

variable {α J : Type} {F : Format} {mode : Mode} {s : Finset Query} {ι : Shape} {κ m n K h : ℕ}

/-- Changing the garbling of a random circuit `z` goes unnoticed if no query is likely to name `z` or a garbled pair
that is valid for it. One such pair may be known, provided that its answer stays the same. -/
theorem spread_of_garble {H : Table} {ν : Law J} {H' : J → Table} {ε : ℝ} (z : J → LabeledCircuit)
    (known : Option GarbledPair)
    (same : ∀ i q, q ≠ .garble (z i) → (∀ e, known = some e → q ≠ .eval e) → H' i q = H q)
    (circuit : ∀ z₀, ν.pr (z · = z₀) ≤ ε)
    (pairs : ∀ e, known ≠ some e → (ν.pr fun i => e.ValidFor H (z i) ∨ e.ValidFor (H' i) (z i)) ≤ ε)
    (answer : ∀ e, known = some e → (ν.pr fun i => oracle F (H' i) (.eval e) ≠ oracle F H (.eval e)) ≤ ε) :
    Spread F H ν H' ε := by
  have nonneg : 0 ≤ ε := (ν.pr_nonneg _).trans (circuit (z ν.nonempty.some))
  have valid (i) (e : GarbledPair) (z₀) (ne : z₀ ≠ z i) : e.ValidFor (H' i) z₀ ↔ e.ValidFor H z₀ := by
    rw [GarbledPair.ValidFor, same i _ (by simpa using ne) (by simp)]; rfl
  rintro ((v | z₀ | e) | ⟨e, e'⟩)
  · exact (ν.pr_eq_zero fun i bad => bad (alike_plain (by simp) (same i _ (by simp) (by simp)))).le.trans nonneg
  · exact le_trans (ν.pr_mono fun i bad => by_contra fun ne =>
      bad (alike_plain (by simp) (same i _ (by simpa using Ne.symm ne) (by simp)))) (circuit z₀)
  · by_cases own : known = some e
    · exact le_trans (ν.pr_mono fun i bad eq => bad (.inl eq)) (answer e own)
    refine le_trans (ν.pr_mono fun i bad => by_contra fun no => bad (alike_eval (same i _ (by simp) ?_) fun z₀ => ?_))
      (pairs e own)
    · rintro _ h ⟨⟩; exact own h
    · by_cases eq : z₀ = z i
      · subst eq; tauto
      · exact valid i e z₀ eq
  · by_cases ne : e = e'
    · exact (ν.pr_eq_zero fun i bad => bad (alike_reveal fun h => (h ne).elim)).le.trans nonneg
    obtain ⟨e₀, one, new⟩ : ∃ e₀, (e₀ = e ∨ e₀ = e') ∧ known ≠ some e₀ := by
      by_cases own : known = some e
      exacts [⟨e', .inr rfl, by simpa [own] using ne⟩, ⟨e, .inl rfl, own⟩]
    refine le_trans (ν.pr_mono fun i bad => by_contra fun no => bad (alike_reveal fun _ z₀ => ?_)) (pairs e₀ new)
    by_cases eq : z₀ = z i
    · subst eq; rcases one with rfl | rfl <;> simp only [not_or] at no <;> simp [no.1, no.2]
    · rw [valid i e z₀ eq, valid i e' z₀ eq]

theorem pr_coordinate_le (le : κ ≤ n) (i : Fin m) {E : (Fin m → Word n) → Prop}
    (unique : ∀ U V, E U → E V → U i = V i) :
    (unif (Fin m → Word n)).pr E ≤ 1 / 2 ^ κ := by
  refine le_trans (Law.pr_mono _ (E' := fun U => ∃ V, E V ∧ V i = U i) fun U hU => ⟨U, hU, rfl⟩) ?_
  rw [unif_pi, Law.pr_pi_apply (fun _ => unif (Word n)) i fun w => ∃ V, E V ∧ V i = w]
  exact pr_word_le le fun v w ⟨U, hU, hv⟩ ⟨V, hV, hw⟩ => hv ▸ hw ▸ unique U V hU hV

theorem toPair_injective : Injective (toPair (ι := ι)) := fun c c' e => by
  simp only [toPair, GarbledPair.mk.injEq, heq_eq_eq, true_and] at e
  exact Prod.ext e.1 e.2

theorem κ_le_u (ι : Shape) : ι.κ ≤ (wrap ι).u := by
  have := Nat.le_mul_of_pos_left (ι.κ + 1) ι.proper.2.1
  show _ ≤ 8 * (ι.size * ι.size) + 2 * (ι.inputs * (ι.κ + 1))
  omega

theorem pr_taken_wrap_le (H : Table) : (unif _).pr (Taken H (wrap ι)) ≤ 1 / 2 ^ ι.κ :=
  (pr_taken_le H _).trans (one_div_pow_le_one_div_pow_of_le one_le_two (κ_le_u ι))

variable (C : Code ι) (x : Word ι.inputs)

/-- To name the circuit is to guess an unused label. -/
theorem pr_circuit_le (X) {E : LabeledCircuit → Prop} (unique : ∀ z z', E z → E z' → z = z') :
    ((unif _).pr fun U => E (withLabels ι C x X U)) ≤ 1 / 2 ^ ι.κ := by
  let i : Fin ι.inputs := ⟨0, ι.proper.2.1⟩
  refine pr_coordinate_le le_rfl i fun U V hU hV => ?_
  have e := unique _ _ hU hV
  simp only [LabeledCircuit.mk.injEq, heq_eq_eq, true_and] at e
  simpa [label] using congrArg Fin.tail (congrFun (congrFun e i) (!x i))

/-- So is naming a second garbled input. -/
theorem pr_second_input_le (X) (e : GarbledPair) :
    ((unif _).pr fun U => ∃ G, e ≠ toPair (G, X) ∧ e.Matches (withLabels ι C x X U) (.word G)) ≤ 1 / 2 ^ ι.κ := by
  have other (U) : (∃ G, e ≠ toPair (G, X) ∧ e.Matches (withLabels ι C x X U) (.word G)) →
      ∃ c : Challenge ι, e = toPair c ∧ c.2 ≠ X ∧ ∀ i, c.2 i ≠ X i → Fin.tail (c.2 i) = U i := by
    rintro ⟨G, ne, G', x', hG, rfl⟩
    obtain rfl := word_inj.1 hG
    refine ⟨(G, fun i => label (X i, U i) (x i) (x' i)), rfl,
      fun eq => ne (congrArg (fun X => toPair (G, X)) eq), fun i => ?_⟩
    by_cases b : x' i = x i <;> simp [label, b]
  by_cases some : ∃ c : Challenge ι, e = toPair c ∧ c.2 ≠ X
  · obtain ⟨c, hc, ne⟩ := some
    obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
    have (U) (hU : ∃ G, e ≠ toPair (G, X) ∧ e.Matches (withLabels ι C x X U) (.word G)) : Fin.tail (c.2 i) = U i := by
      obtain ⟨c', hc', -, tail⟩ := other U hU
      obtain rfl := toPair_injective (hc.symm.trans hc')
      exact tail i ne
    exact pr_coordinate_le le_rfl i fun U V hU hV => (this U hU).symm.trans (this V hV)
  · rw [Law.pr_eq_zero _ fun U hU => some ((other U hU).imp fun _ h => ⟨h.1, h.2.1⟩)]; positivity

/-- Someone who has seen no label does not notice that the circuit has been garbled. -/
theorem spread_garbling (H : Table) (r : Answer) :
    Spread F H ((unif _).prod (unif _)) (fun p => update H (.garble (withLabels ι C x p.1 p.2)) r)
      (1 / 2 ^ ι.κ + 1 / 2 ^ ι.κ) := by
  refine spread_of_garble (fun p => withLabels ι C x p.1 p.2) none (fun p q ne _ => update_of_ne ne _ _) (fun z₀ => ?_)
    (fun e _ => ?_) (by simp)
  · rw [Law.pr_prod]
    exact Law.ex_le_const _ fun X => (pr_circuit_le C x X (E := (· = z₀)) fun _ _ a b => a.trans b.symm).trans
      (le_add_of_nonneg_left (by positivity))
  refine (Law.pr_le_add _ (F := fun p => ∃ G, e = toPair (G, p.1))
    (G := fun p => ∃ G, e ≠ toPair (G, p.1) ∧ e.Matches (withLabels ι C x p.1 p.2) (.word G)) fun p valid => ?_).trans
    (add_le_add ?_ ?_)
  · obtain ⟨G, x', hx⟩ : ∃ G x', e = (withLabels ι C x p.1 p.2).encode G x' := by
      rcases valid with ⟨G, x', -, h⟩ | ⟨G, x', -, h⟩ <;> exact ⟨G, x', h⟩
    exact (Classical.em (e = toPair (G, p.1))).imp (⟨G, ·⟩) (⟨G, ·, G, x', rfl, hx⟩)
  · rw [Law.pr_prod']
    exact Law.ex_le_const _ fun _ => pr_coordinate_le (Nat.le_succ _) ⟨0, ι.proper.2.1⟩ fun X Y ⟨_, hX⟩ ⟨_, hY⟩ =>
      congrFun (congrArg Prod.snd (toPair_injective (hX.symm.trans hY))) _
  · rw [Law.pr_prod]; exact Law.ex_le_const _ fun X => pr_second_input_le C x X e

/-- The output of the circuit, as the oracle computes it. -/
def output (F : Format) (H : Table) : Word ι.outputs := (F.circuit (wrap ι) C x).run (oracle F H)

/-- Someone who has seen one garbled input cannot tell the real garbling from a table entry that holds the output. -/
theorem spread_ideal {H : Table} (free : CollisionFree 0 H) {G} (new : ¬Taken H (wrap ι) G) (X) :
    Spread F (update H (.eval (toPair (G, X))) (.word (output C x F H))) (unif _)
      (fun U => update H (.garble (withLabels ι C x X U)) (.word G))
      (1 / 2 ^ ι.κ + 1 / 2 ^ ι.κ +
        (unif _).pr fun U => output C x F (update H (.garble (withLabels ι C x X U)) (.word G)) ≠ output C x F H) := by
  have unchanged (e : GarbledPair) (z) :
      e.ValidFor (update H (.eval (toPair (G, X))) (.word (output C x F H))) z ↔ e.ValidFor H z := by
    simp [GarbledPair.ValidFor]
  have invalid (z) : ¬(toPair (G, X)).ValidFor H z := fun m =>
    new ⟨z, (GarbledPair.Matches.shape_eq m).symm, GarbledPair.Matches.answer_eq m⟩
  refine spread_of_garble (withLabels ι C x X) (some (toPair (G, X))) (fun U q ne ne' => ?_)
    (fun z₀ => ?_) (fun e ne => ?_) ?_
  · rw [update_of_ne ne, update_of_ne (ne' _ rfl)]
  · exact (pr_circuit_le C x X (E := (· = z₀)) fun _ _ a b => a.trans b.symm).trans
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (Law.pr_nonneg _ _))
  · refine le_trans (Law.pr_le_add _ fun U valid => valid.imp (unchanged e _).1 fun m => ?_)
      ((add_le_add (pr_circuit_le C x X (E := e.ValidFor H) fun _ _ => free.unique (large_zero _))
        (pr_second_input_le C x X e)).trans (le_add_of_nonneg_right (Law.pr_nonneg _ _)))
    exact ⟨G, fun eq => ne (congrArg some eq.symm), by simpa [GarbledPair.ValidFor] using m⟩
  · rintro _ ⟨⟩
    refine (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1 / 2 ^ ι.κ + 1 / 2 ^ ι.κ)).trans'
      (Law.pr_mono _ fun U ne same => ne ?_)
    have pair : (withLabels ι C x X U).encode G x = toPair (G, X) := by simp [LabeledCircuit.encode, toPair, label]
    have real := oracle_encode F (H := update H (.garble (withLabels ι C x X U)) (.word G)) (z := withLabels ι C x X U)
      (G := G) (x := x) (update_self _ _ _) fun z m => by_contra fun ne => invalid z (by
        rwa [pair, GarbledPair.ValidFor, update_of_ne fun e => ne (Query.garble.inj e)] at m)
    rw [pair] at real
    rw [real, oracle_eval, first_eq_none.2 fun z m => invalid z ((unchanged _ z).1 m), Option.elim_none, update_self]
    exact congrArg Answer.word same

variable {B : Challenge ι → Table → Law α}

/-- The probability that the test accepts in the game `G(y)`. -/
def ideal (B : Challenge ι → Table → Law α) (test : α → Prop) (y : Word ι.outputs) (H : Table) : ℝ :=
  (unif _).ex fun c => (B c (update H (.eval (toPair c)) (.word y))).pr test

/-- The probability that the test accepts when the adversary receives the garbling of `C` and `x`. -/
def real (B : Challenge ι → Table → Law α) (test : α → Prop) (C : Code ι) (x : Word ι.inputs) (H : Table) : ℝ :=
  (unif _).ex fun r => (B (challenge H ι C x (seedLabels H ι r)) H).pr test

/-- A freshly drawn garbling with uniform labels is as good as the game `G(y)`. -/
theorem fresh_garbling_le (cheap : ∀ c, RandomLocal F (B c) h) (small : Local F (output C x F) h)
    (test : α → Prop) {H : Table} (free : CollisionFree 0 H) :
    (((unif _).prod (unif _)).ex fun p => (unif _).ex fun G =>
      (B (G, p.1) (update H (.garble (withLabels ι C x p.1 p.2)) (.word G))).pr test) ≤
        ideal B test (output C x F H) H + (1 + 2 * h + 2 * h * h) * (1 / 2 ^ ι.κ) := by
  have each (G) : (((unif _).prod (unif _)).ex fun p =>
      (B (G, p.1) (update H (.garble (withLabels ι C x p.1 p.2)) (.word G))).pr test) ≤
      ((unif _).ex fun X => (B (G, X) (update H (.eval (toPair (G, X))) (.word (output C x F H)))).pr test) +
        (2 * h + 2 * h * h) * (1 / 2 ^ ι.κ) + if Taken H (wrap ι) G then 1 else 0 := by
    split_ifs with taken
    · exact (Law.ex_le_const _ fun _ => Law.pr_le_one _ _).trans
        (le_add_of_nonneg_left (add_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (by positivity)))
    have view := (unif _).ex_mono fun X => (cheap (G, X)).pr_le (spread_ideal C x free taken X) fun _ => test
    have run := mul_le_mul_of_nonneg_left (small.pr_ne_le (spread_garbling C x H (.word G))) (Nat.cast_nonneg h)
    rw [Law.pr_prod] at run
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const] at view
    rw [Law.ex_prod]
    dsimp only at run ⊢
    linarith
  have mean := (unif _).ex_mono each
  rw [Law.ex_add, Law.ex_add, Law.ex_const, ← Law.pr_eq] at mean
  rw [Law.ex_comm, ideal, ex_unif_pair]
  linarith [pr_taken_wrap_le (ι := ι) H]

/-- A real garbled pair is as good as the game `G(y)`, where `y` is the output of the circuit. -/
theorem real_dominated (mem : ∀ q : Query, q.length ≤ 4 * (wrap ι).u → q ∈ s) (cheap : ∀ c, RandomLocal F (B c) h)
    (small : Local F (output C x F) h) (test : α → Prop) :
    Dominated F (tableOn mode s) K (real B test C x)
      fun H => ideal B test (output C x F H) H + (3 * K + 3 * h + 2 * h * h + 4) * (1 / 2 ^ ι.κ) := by
  have garbling := Dominated.redraw (F := F) (K := K) (T := tableOn mode s) (μ := unif (Word (4 * (wrap ι).u)))
    (ν := (unif _).prod (unif _)) (patch := fun p G H => update H (.garble (withLabels ι C x p.1 p.2)) (.word G))
    (Φ := fun p H => (B (toWord _ (H (.garble (withLabels ι C x p.1 p.2))), p.1) H).pr test)
    (fun p => reversible_update (mem _ le_rfl) (entry_garble _)) (fun H G => spread_garbling C x H _)
    (fun p H free => le_trans (Law.pr_mono _ fun G bad => by_contra fun new => bad (collisionFree_update free new))
      ((pr_taken_wrap_le H).trans (le_add_of_nonneg_left (by positivity))))
    (fun _ _ => Law.pr_nonneg _ _) fun _ _ => Law.pr_le_one _ _
  refine ((forget_seed mem cheap test C x).trans (.of_le fun H _ => ?_)).trans
    ((garbling.add_const ((K + 1 + h) * (1 / 2 ^ ι.κ))).trans (.of_le fun H free => ?_))
  · rw [ex_challenge H C x fun c => (B c H).pr test]
  · simp only [update_self, toWord_word]
    linarith [fresh_garbling_le C x cheap small test free]

/-- With the blind oracle, a uniform string is as good as the game `G(y)` for a uniform `y`. -/
theorem uniform_dominated (mem : ∀ q : Query, q.length ≤ 4 * (wrap ι).u → q ∈ s) (test : α → Prop) :
    Dominated F (tableOn .blind s) K (fun H => (unif _).ex fun c => (B c H).pr test)
      fun H => ((unif _).ex fun y => ideal B test y H) + (K + 1) * (1 / 2 ^ ι.κ) := by
  refine (Dominated.redraw (μ := unif (Word ι.outputs)) (patch := fun c y H => update H (.eval (toPair c)) (.word y))
    (ε := 1 / 2 ^ ι.κ) (Φ := fun c H => (B c H).pr test) (fun c => reversible_update (mem _ le_rfl) rfl)
    (fun H y q => ?_) (fun c H free => ?_) (fun _ _ => Law.pr_nonneg _ _) fun _ _ => Law.pr_le_one _ _).trans
    (.of_le fun H _ => by rw [Law.ex_comm]; exact le_rfl)
  · refine le_trans (Law.pr_mono _ (E' := fun c => q = .ask (.eval (toPair c))) fun c bad => by_contra fun ne =>
      bad (alike_of_garble_eq (by simp) fun p hp => update_of_ne (fun e => ne (hp.trans (congrArg _ e))) _ _)) ?_
    rw [pr_unif_prod]
    exact Law.ex_le_const _ fun G => pr_coordinate_le (Nat.le_succ _) ⟨0, ι.proper.2.1⟩ fun X Y hX hY =>
      congrFun (congrArg Prod.snd (toPair_injective (Query.eval.inj (EveQuery.ask.inj (hX.symm.trans hY))))) _
  · rw [Law.pr_eq_zero _ fun y bad => bad (by simpa [CollisionFree] using free)]; positivity

end Garbling.Separation
