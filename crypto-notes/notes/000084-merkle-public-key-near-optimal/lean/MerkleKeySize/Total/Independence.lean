import MerkleKeySize.Attack.Potential

/-!
# A short message says little to someone who looked elsewhere (Lemma 7.1)

Alice knows the oracle on a set `S`, and each unrecorded point lies in `S` with probability at most `θ`. Bob runs `A` and
sends a short message `Y`. Then the message is nearly independent of what Alice knows.

The proof compares the run of Bob, given his message, with a run that is steered toward that message only at the points
outside `S` (the paper's `B₀`). The second run tells Alice nothing. The two differ by a fraction `θ` of the information in
the message. We fix Bob's coins, and average over them at the end.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Record Real
open scoped Classical

section
variable {Q R α β ι : Type} [Finite Q] [Finite R] [Nonempty R]

/-- The record after a run whose answers are uniform in `S`, and are steered toward the event `F` elsewhere. -/
def steeredOutside (F : (Q → R) → Prop) (S : Finset Q) : QueryAlg Q R α → Record Q R → Law (Record Q R)
  | .ret _, L => Law.pure L
  | .ask x k, L =>
    match L x with
    | some y => steeredOutside F S (k y) L
    | none => (if x ∈ S then unif R else L.answer F x).bind fun y => steeredOutside F S (k y) (L.set x y)

variable {E F : (Q → R) → Prop} {S : Finset Q} {A : QueryAlg Q R α} {L : Record Q R}

/-- The steering cannot be seen from within `S`. -/
theorem ex_steeredOutside_pr (h : DependsOn E S) : (steeredOutside F S A L).ex (·.oracles.pr E) = L.oracles.pr E := by
  induction A generalizing L with
  | ret a => rfl
  | ask x k ih =>
    cases known : L x <;> simp only [steeredOutside, known, Law.ex_bind, ih]
    split_ifs with mem
    · exact (ex_oracles_new known _).symm
    · have unseen O y : E (Function.update O x y) = E O :=
        h fun z hz => Function.update_of_ne (fun e : z = x => mem (e ▸ hz)) ..
      simp only [oracles_set, Law.pr_map, unseen, Law.ex_const]

private theorem support_answer_subset (x : Q) :
    (L.answer F x).support ⊆ (if x ∈ S then unif R else L.answer F x).support := by
  split_ifs <;> simp [Law.support_subset_support_unif]

theorem support_view_subset (pos : 0 < L.oracles.pr F) : (L.view F A).support ⊆ (steeredOutside F S A L).support := by
  induction A generalizing L with
  | ret a => simp [view_ret, steeredOutside]
  | ask x k ih =>
    cases known : L x with
    | some y => simpa only [steeredOutside, known, view_ask_old known] using ih y pos
    | none =>
      simp only [steeredOutside, known, view_ask_new pos known]
      exact Law.support_bind_mono (support_answer_subset x) fun y hy => ih y (pr_set_pos pos known hy)

/-- **Step 1.** Only a fraction `θ` of the information in `F` concerns points of a random set `S`. -/
theorem ex_klDiv_steeredOutside_le (μ : Law ι) (S : ι → Finset Q) {θ : ℝ} (nonneg : 0 ≤ θ)
    (light : ∀ x, L x = none → μ.pr (x ∈ S ·) ≤ θ) (pos : 0 < L.oracles.pr F) :
    (μ.ex fun r => klDiv (L.view F A) (steeredOutside F (S r) A L)) ≤ θ * L.surprise F := by
  induction A generalizing L with
  | ret a => simpa [view_ret, steeredOutside] using mul_nonneg nonneg (L.surprise_nonneg F)
  | ask x k ih =>
    cases known : L x with
    | some y => simpa only [steeredOutside, known, view_ask_old known] using ih y light pos
    | none =>
      simp only [steeredOutside, known, view_ask_new pos known]
      refine (μ.ex_mono fun r => klDiv_bind_le_add (support_answer_subset x) fun y hy =>
        support_view_subset (pr_set_pos pos known hy)).trans ?_
      rw [Law.ex_add, Law.ex_comm, surprise_eq_klDiv_add pos known, mul_add, ← Law.ex_const_mul]
      refine add_le_add ?_ (Law.ex_mono_support _ fun y hy =>
        ih y (fun z hz => light z (set_eq_none.1 hz).2) (pr_set_pos pos known hy))
      simp only [apply_ite (klDiv _), klDiv_self, Law.ex_ite, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (light x known) (klDiv_nonneg (Law.support_subset_support_unif _))

/-- **Step 2,** for fixed coins of Alice. The event `E` is that they yield the public key, and `test` is any test of the
output of `A` against what she knows. On the right, the output comes from an independent fresh oracle. -/
theorem pr_test_le {test : α → (Q → R) → Prop} (hE : DependsOn E S) (htest : ∀ y, DependsOn (test y) S)
    (pos : 0 < L.oracles.pr E) :
    ((L.oracles.cond E).pr fun O => test (A.run O) O) ≤
      (L.oracles.ex fun O => (L.oracles.cond E).pr (test (A.run O))) + √(L.noticed E A / 2) +
        (L.oracles.map (A.run ·)).ex fun y => statDist (L.view (A.run · = y) A) (steeredOutside (A.run · = y) S A L) := by
  -- `g` is the paper's density `ḡ`, and `h y` is the part of it that passes the test.
  let g (L' : Record Q R) := L'.oracles.pr E / L.oracles.pr E
  let h y (L' : Record Q R) := (L'.oracles.pr fun O => E O ∧ test y O) / L.oracles.pr E
  have density (φ : α → Record Q R → (Q → R) → Prop) : ((L.oracles.cond E).pr fun O => φ (A.run O) (L.add A O) O) =
      L.oracles.ex fun O => ((L.add A O).oracles.pr fun O' => E O' ∧ φ (A.run O) (L.add A O) O') / L.oracles.pr E := by
    simp only [Law.pr_cond pos, Law.ex_div_const]
    simp only [Law.pr_eq, L.ex_oracles_add A fun y L' O => if E O ∧ φ y L' O then 1 else 0]
  -- Cutting the density off at 1 costs `τ₁`.
  have cut : ((L.oracles.cond E).pr fun O => test (A.run O) O) ≤
      (L.oracles.ex fun O => min (h (A.run O) (L.add A O)) 1) + √(L.noticed E A / 2) := by
    have close := (L.klAtMost_noticed E A).close.pr_le (1 < g ·)
    rw [view, Law.pr_map, Law.pr_map, density fun _ L' _ => 1 < g L', L.oracles.pr_eq fun O => 1 < g (L.add A O)] at close
    have pointwise y L' : h y L' + (if 1 < g L' then 1 else 0) ≤
        min (h y L') 1 + (L'.oracles.pr fun O => E O ∧ 1 < g L') / L.oracles.pr E := by
      have part : h y L' ≤ g L' := div_le_div_of_nonneg_right (Law.pr_mono _ fun _ => And.left) pos.le
      split_ifs with large
      · simp only [large, and_true]
        change _ ≤ _ + g L'
        rcases min_choice (h y L') 1 with e | e <;> linarith
      · simp [large, part.trans (not_lt.1 large)]
    have := L.oracles.ex_mono fun O => pointwise (A.run O) (L.add A O)
    rw [Law.ex_add, Law.ex_add] at this
    rw [density fun y _ => test y]
    linarith
  -- Passing to the steered run costs `τ₂`, and makes the output independent of what Alice knows.
  have steer : (L.oracles.ex fun O => min (h (A.run O) (L.add A O)) 1) ≤ (L.oracles.map (A.run ·)).ex fun y =>
      (L.oracles.cond E).pr (test y) + statDist (L.view (A.run · = y) A) (steeredOutside (A.run · = y) S A L) := by
    rw [← L.oracles.ex_ex_cond (A.run ·) fun y O => min (h y (L.add A O)) 1]
    refine Law.ex_mono _ fun y => ?_
    have close := (close_statDist (L.view (A.run · = y) A) (steeredOutside (A.run · = y) S A L)).abs_ex_sub_le
      (φ := fun L' => min (h y L') 1) (fun _ => le_min (div_nonneg (Law.pr_nonneg ..) pos.le) zero_le_one)
      fun _ => min_le_right _ _
    have unseen : (steeredOutside (A.run · = y) S A L).ex (h y) = (L.oracles.cond E).pr (test y) := by
      rw [Law.ex_div_const, ex_steeredOutside_pr fun _ _ e => congrArg₂ And (hE e) (htest y e), Law.pr_cond pos]
    exact (sub_le_iff_le_add'.1 (le_of_abs_le close)).trans
      (add_le_add ((Law.ex_mono _ fun _ => min_le_left _ _).trans unseen.le) le_rfl)
  simp only [Law.ex_add, Law.ex_map] at steer ⊢
  linarith

/-- The distance `τ₂` is at most `√(θ G' / 2)`, if the output has `G'` nats. -/
theorem ex_statDist_steeredOutside_le [Fintype α] (μ : Law ι) (S : ι → Finset Q) {θ : ℝ} (nonneg : 0 ≤ θ)
    (light : ∀ x, L x = none → μ.pr (x ∈ S ·) ≤ θ) (A : QueryAlg Q R α) :
    (μ.ex fun r => (L.oracles.map (A.run ·)).ex fun y =>
      statDist (L.view (A.run · = y) A) (steeredOutside (A.run · = y) (S r) A L)) ≤ √(θ * log (Fintype.card α) / 2) := by
  rw [Law.ex_comm]
  refine le_trans (Law.ex_mono_support _ fun y hy => ?_) (ex_sqrt_half_le (L.oracles.map (A.run ·))
    (f := fun y => θ * L.surprise (A.run · = y)) (fun _ => mul_nonneg nonneg (surprise_nonneg ..)) ?_)
  · have pos : 0 < L.oracles.pr (A.run · = y) := Law.mass_pos hy
    refine (ex_statDist_le_sqrt_ex_klDiv μ fun r _ => support_view_subset pos).trans ?_
    gcongr
    exact ex_klDiv_steeredOutside_le μ S nonneg light pos
  · rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (ex_neg_log_mass_le (L.oracles.map (A.run ·))) nonneg

end

/-- **Lemma 7.1.** A function `Y` of Bob's output is nearly independent of what Alice knows: any `test` that it passes with
the real Alice, it passes nearly as often with an invented one, `w'`. -/
theorem KEM.State.chance_le_of_independent {PK CT Key β : Type} [Fintype β] {E : KEM PK CT Key} (σ : E.State)
    {S : E.AliceCoins → Finset E.Point} {θ : ℝ} (nonneg : 0 ≤ θ) (light : ∀ x, σ.record x = none → σ.coins.pr (x ∈ S ·) ≤ θ)
    (hkey : ∀ r, DependsOn (σ.Yields r) (S r)) (Y : CT × Option Key → β) (test : β → E.World → Prop)
    (htest : ∀ r y, DependsOn (fun O => test y (r, O)) (S r)) :
    (σ.chance fun w bob => test (Y bob) w) ≤ (σ.posterior.ex fun w' => σ.chance fun _ bob => test (Y bob) w') +
      2 * √(σ.noticed σ.encryption / 2) + √(θ * log (Fintype.card β) / 2) := by
  let invented (bob : CT × Option Key) := σ.posterior.pr (test (Y bob))
  -- For fixed coins of Bob, Steps 1 and 2 replace his output by one from a fresh oracle.
  have fixed ω : (σ.posterior.pr fun w => test (Y ((E.enc σ.pk ω).run w.2)) w) ≤
      (σ.record.oracles.ex fun O => invented ((E.enc σ.pk ω).run O)) +
        √((σ.coins.ex fun r => σ.record.noticed (σ.Yields r) (E.enc σ.pk ω)) / 2) + √(θ * log (Fintype.card β) / 2) := by
    have each := σ.coins.ex_mono_support fun r hr =>
      pr_test_le (A := (E.enc σ.pk ω).map Y) (hkey r) (htest r) (σ.pr_yields_pos hr)
    rw [Law.ex_add, Law.ex_add] at each
    refine le_trans (le_of_eq ?_) (each.trans (add_le_add (add_le_add (le_of_eq ?_) ?_)
      (ex_statDist_steeredOutside_le σ.coins S nonneg light _)))
    · simp only [QueryAlg.run_map]
      exact σ.ex_posterior _
    · simp only [QueryAlg.run_map]
      exact (Law.ex_comm ..).trans (Law.ex_congr _ fun O => (σ.ex_posterior fun w => (Law.pure w).pr (test _)).symm)
    · have same : σ.record.add ((E.enc σ.pk ω).map Y) = σ.record.add (E.enc σ.pk ω) := by funext O x; simp [Record.add]
      exact ex_sqrt_half_le _ (fun _ => Record.noticed_nonneg ..) (by simp only [Record.noticed, view, same, le_rfl])
  -- Restoring the true distribution of his output costs `τ₁` again.
  have restore := le_of_abs_le ((σ.close_fresh σ.encryption).symm.abs_ex_sub_le (φ := invented)
    (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..)
  have jensen := ex_sqrt_half_le (unif E.BobCoins) (c := σ.noticed σ.encryption)
    (fun ω => σ.coins.ex_nonneg _ fun r => σ.record.noticed_nonneg (σ.Yields r) (E.enc σ.pk ω)) le_rfl
  have averaged := (unif E.BobCoins).ex_mono fixed
  have real : (σ.chance fun w bob => test (Y bob) w) =
    (unif E.BobCoins).ex fun ω => σ.posterior.pr fun w => test (Y ((E.enc σ.pk ω).run w.2)) w := Law.ex_comm ..
  have independent : (σ.posterior.ex fun w' => σ.chance fun _ bob => test (Y bob) w') =
    (σ.encryption.bind fun A => σ.posterior.map (A.run ·.2)).ex invented :=
    (Law.ex_comm σ.posterior (σ.posterior.prod (unif E.BobCoins)) fun w' p =>
      (Law.pure w').pr (test (Y ((E.enc σ.pk p.2).run p.1.2)))).trans (Law.ex_prod' ..)
  simp only [Law.ex_add, Law.ex_const] at averaged
  change ((unif E.BobCoins).ex fun ω => σ.record.oracles.ex fun O => invented ((E.enc σ.pk ω).run O)) - _ ≤ _ at restore
  linarith

end MerkleKeySize
