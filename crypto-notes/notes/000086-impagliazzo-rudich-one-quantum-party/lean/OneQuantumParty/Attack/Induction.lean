import OneQuantumParty.Attack.Phase

/-!
# Backwards through the protocol

Eve wins the hybrid execution from every picture. At the end of the protocol this is because the parties are
independent. A message preserves the picture exactly, and before a query she plays one phase of the attack.
-/

noncomputable section
namespace OneQuantumParty
open Finset Matrix Shared.Quantum Cryptography
variable {X Y B Q Q' M K α : Type}

open Classical in
/-- Eve loses 1 if the keys agree, and gains 1 if her guess is right. -/
def loss (party : Party) (guess : List M → K) (t : List M) (a b : K) : ℝ :=
  (if a = b then 1 else 0) - if guess t = party.key a b then 1 else 0

theorem abs_loss_le (party : Party) (guess : List M → K) (t : List M) (a b : K) : |loss party guess t a b| ≤ 1 := by
  unfold loss
  split_ifs <;> norm_num

/-- If the keys are independent, then a party's most likely key is right at least as often as the keys agree. -/
theorem exists_guess_of_independent [Fintype K] [Nonempty K] (party : Party) {alice : K → ℝ} (nonneg : ∀ a, 0 ≤ alice a)
    (bob : Law K) : ∃ g, (bob.ex fun b => ∑ a, loss party (fun _ : List M => g) [] a b * alice a) ≤ 0 := by
  classical
  cases party with
  | alice =>
    have loss_alice (g a b : K) : loss .alice (fun _ : List M => g) [] a b =
      (if a = b then 1 else 0) - if g = a then 1 else 0 := rfl
    obtain ⟨g, best⟩ := bob.exists_ex_le alice
    exact ⟨g, by simpa [loss_alice, sub_mul, Law.ex_sub] using best⟩
  | bob =>
    have loss_bob (g a b : K) : loss .bob (fun _ : List M => g) [] a b =
      (if a = b then 1 else 0) - if g = b then 1 else 0 := rfl
    obtain ⟨g, -, best⟩ := exists_max_image univ bob.mass univ_nonempty
    have : bob.ex alice ≤ bob.mass g * ∑ a, alice a := by
      rw [Law.ex_eq_sum_mass, mul_sum]
      exact sum_le_sum fun a h => mul_le_mul_of_nonneg_right (best a h) (nonneg a)
    exact ⟨g, by simpa [loss_bob, sub_mul, mul_sub, Law.ex_eq_sum_mass] using this⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype Q] [Fintype Q'] {n k m : ℕ}
  (a : Parameters n (Fintype.card Y))

/-! ## A message changes nothing on average -/

namespace Picture

/-- The picture after Alice has applied `L`. -/
def applying (ξ : Picture X Y B Q) (L : Matrix Q' Q ℂ) : Picture X Y B Q' := { ξ with alice := fun G => L *ᵥ ξ.alice G }

omit [Fintype Y] [Nonempty Y] [Fintype Q'] in
theorem Valid.applying {ξ : Picture X Y B Q} {T : ℕ} (valid : ξ.Valid k T) (L : Matrix Q' Q ℂ) :
    (ξ.applying L).Valid k T := ⟨valid.degree.mulVec L, valid.queried, valid.spent⟩

theorem sum_allowance_applying [Fintype α] (ξ : Picture X Y B Q) {L : α → Matrix Q' Q ℂ}
    (total : ∀ ψ, ∑ i, normSq (L i *ᵥ ψ) = normSq ψ) : ∑ i, (ξ.applying (L i)).allowance a m = ξ.allowance a m := by
  have exposure : ∑ i, (ξ.applying (L i)).exposure = ξ.exposure := by
    simp only [exposure, applying, unread, weight]
    rw [sum_comm]
    simp only [← mul_sum, sum_influence_mulVec total]
  have cost : ∑ i, (ξ.applying (L i)).cost a.q View.queried = ξ.cost a.q View.queried := by
    rw [cost, ← sum_mass_mulVec total, mul_sum]; rfl
  have mass : ∑ i, mass (ξ.applying (L i)).alice = mass ξ.alice := sum_mass_mulVec total _
  simp only [allowance, sum_add_distrib, ← mul_sum, ← sum_div, exposure, cost, mass]

/-- The allowance depends on Bob only through the weights, and is affine in them. -/
theorem ex_allowance_views (ξ : Picture X Y B Q) (μ : Law α) (ν : α → Law (View X Y B))
    (same : ∀ x, (μ.bind ν).pr (x ∈ ·.queried) = ξ.weight View.queried x) :
    (μ.ex fun i => allowance a { ξ with views := ν i } m) = ξ.allowance a m := by
  simp only [allowance, cost, exposure, ← same]
  simp only [spent, unread, weight, Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_const_mul, Law.ex_mul_const,
    Law.ex_sum, Law.pr_bind]

end Picture

/-! ## The induction -/

namespace Steps
variable {X' Y' W E : Type} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y']
  [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Fintype M] [Fintype K]
  (S : Steps X' Y' (Memory X' Y' W) B M K) (o : Access X Y X' Y') (party : Party)

variable (E) in
/-- The game of guessing the key of `party` in the hybrid execution of `S`. -/
def game : Game X Y B (Memory X' Y' W × E) M K :=
  fun O guess b ψ => S.mean (fun e => o.oracle (O e)) (loss party guess) b (reduced ψ)

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
theorem isTest_game (O : Moment M → X → Y) (guess : List M → K) (b : B) : IsTest (S.game E o party O guess b) :=
  S.isTest_mean _ (abs_loss_le party guess) b

variable [Nonempty K] {a S o party} {next : M → Steps X' Y' (Memory X' Y' W) B M K}

omit [Fintype X] [DecidableEq X] [Nonempty Y] in
private theorem sparsity_nonneg : 0 ≤ m * (a.J * a.p) := by have := a.p_pos; positivity

omit [DecidableEq E] in
/-- At the end, the picture makes the two keys independent. -/
theorem won_finish {aliceKey : K → Op (Memory X' Y' W)} (povm : IsPOVM aliceKey) (bobKey : B → K) :
    Won a ((finish aliceKey povm bobKey : Steps X' Y' _ B M K).game E o party) k m := fun ξ valid => by
  obtain ⟨g, good⟩ := exists_guess_of_independent (M := M) party
    (fun key => Law.ex_nonneg (unif (X → Y)) _ fun G =>
      expectation_nonneg (povm.posSemidef key) (posSemidef_reduced (ξ.alice G)))
    (ξ.views.map fun v => bobKey v.memory)
  refine ⟨_, .blind g valid.spent sparsity_nonneg, le_trans (le_of_eq ?_) (good.trans (Picture.allowance_nonneg a))⟩
  simp only [Law.ex_pure, Law.ex_map, Picture.ex, Strategy.play, game, mean, Law.ex_sum, Strategy.blind,
    QueryAlg.run_ret, Law.ex_const_mul]

theorem won_aliceComputes {Φ : Op (Memory X' Y' W) → Op (Memory X' Y' W)} (channel : IsChannel Φ)
    (won : ∀ d, Won a (S.game (Fin d × E) o party) k m) : Won a ((aliceComputes Φ channel S).game E o party) k m := by
  intro ξ valid
  obtain ⟨d, L, total, same⟩ := purify_channel channel E
  obtain ⟨σ, admissible, loss⟩ := won d _ (valid.applying L)
  refine ⟨σ, admissible, ?_⟩
  rw [← ξ.sum_allowance_applying a (L := fun _ : Unit => L) (by simpa using total), Fintype.sum_unique]
  simp only [Picture.ex, Strategy.play, game, mean, same]
  exact loss

theorem won_aliceSends {Φ : M → Op (Memory X' Y' W) → Op (Memory X' Y' W)} (instrument : IsInstrument Φ)
    (won : ∀ d μ, Won a ((next μ).game (Fin d × E) o party) k m) :
    Won a ((aliceSends Φ instrument next).game E o party) k m := by
  intro ξ valid
  obtain ⟨d, L, total, same⟩ := purify_instrument instrument E
  choose σ admissible loss using fun μ => won d μ _ (valid.applying (L μ))
  refine ⟨_, .afterMessage admissible valid.spent sparsity_nonneg, ?_⟩
  calc _ = ∑ μ, (Law.pi σ).ex fun s => (ξ.applying (L μ)).ex ((s μ).play ((next μ).game _ o party)) := by
        simp only [Law.ex_map, Picture.ex, Strategy.play, game, mean, same, Law.ex_sum]
        rfl
    _ ≤ ∑ μ, (ξ.applying (L μ)).allowance a m := sum_le_sum fun μ _ =>
        (Law.ex_pi_apply σ μ fun s => (ξ.applying (L μ)).ex (s.play _)).trans_le (loss μ)
    _ = _ := ξ.sum_allowance_applying a total

omit [DecidableEq E] [Nonempty K] in
theorem won_bobComputes (step : B → Law B) (won : Won a (S.game E o party) k m) :
    Won a ((bobComputes step S).game E o party) k m := by
  intro ξ valid
  let ν : Law (View X Y B) := ξ.views.bind fun v => (step v.memory).map fun b => { v with memory := b }
  obtain ⟨σ, admissible, loss⟩ := won { ξ with views := ν } ⟨valid.degree, fun _ h => by
    obtain ⟨v, hv, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 h
    exact valid.queried v hv, valid.spent⟩
  refine ⟨σ, admissible, le_trans (le_of_eq ?_) (loss.trans_eq (ξ.ex_allowance_views a (.pure ()) (fun _ => ν) ?_))⟩
  · exact σ.ex_congr fun s => ξ.views.ex_congr fun v => Law.ex_comm _ (step v.memory) _
  · refine fun x => ξ.views.ex_congr fun v => ?_
    by_cases h : x ∈ v.queried
    · exact ((step v.memory).pr_eq_one fun _ => h).trans (ite_eq_left h).symm
    · exact ((step v.memory).pr_eq_zero fun _ => h).trans (ite_eq_right h).symm

omit [DecidableEq E] in
theorem won_bobSends (message : B → M) (won : ∀ μ, Won a ((next μ).game E o party) k m) :
    Won a ((bobSends message next).game E o party) k m := by
  intro ξ valid
  let sent : Law M := ξ.views.map fun v => message v.memory
  let given (μ : M) : Picture X Y B _ := { ξ with views := ξ.views.cond fun v => message v.memory = μ }
  choose σ admissible loss using fun μ =>
    won μ (given μ) ⟨valid.degree, fun v h => valid.queried v (Law.support_cond_subset _ _ h), valid.spent⟩
  refine ⟨_, .afterMessage admissible valid.spent sparsity_nonneg, ?_⟩
  calc _ = (Law.pi σ).ex fun s => sent.ex fun μ => (given μ).ex ((s μ).play ((next μ).game E o party)) :=
        (Law.pi σ).ex_congr fun s => by simp only [Picture.ex, sent, given, Law.ex_ex_cond]; rfl
    _ ≤ sent.ex fun μ => (given μ).allowance a m := by
        rw [Law.ex_comm]
        exact sent.ex_mono fun μ => (Law.ex_pi_apply σ μ fun s => (given μ).ex (s.play _)).trans_le (loss μ)
    _ = _ := ξ.ex_allowance_views a sent _ fun x => by rw [Law.map_bind_cond]; rfl

/-- **Eve wins the hybrid execution** of the rest of any protocol, from any picture. -/
theorem won (few : S.AtMost m) (total : k + m ≤ n) : Won a (S.game E o party) k m := by
  induction S generalizing E k m with
  | finish aliceKey povm bobKey => exact won_finish povm bobKey
  | aliceComputes Φ channel next ih => exact won_aliceComputes channel fun _ => ih few total
  | aliceSends Φ instrument next ih => exact won_aliceSends instrument fun _ μ => ih μ (few μ) total
  | bobComputes step next ih => exact won_bobComputes step (ih few total)
  | bobSends message next ih => exact won_bobSends message fun μ => ih μ (few μ) total
  | aliceQueries next ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' few.1
    refine (ih (m := m) few.2 (by omega)).phase (isTest_game _ o party) (by omega) (S := View.queried) (by simp)
      fun ξ valid light => ?_
    obtain ⟨ξ', after, close⟩ := Picture.alice_query o valid light a.γ_pos
      ((le_mul_of_one_le_left a.q_pos.le (by exact_mod_cast a.n_pos)).trans a.unpredictable)
    refine ⟨ξ', after, fun s => le_trans (le_of_eq ?_) (close (s.play _) fun _ _ => next.isTest_game ..)⟩
    simp only [Picture.ex, Strategy.play, Strategy.afterQuery, game, mean, quantumQuery_reduced]
  | bobQueries point store next ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' few.1
    refine (ih (m := m) few.2 (by omega)).phase (isTest_game _ o party) (by omega)
      (View.card_queriedWith_sdiff fun b => o.point (point b)) fun ξ valid light => ?_
    obtain ⟨ξ', after, close⟩ := Picture.bob_query _ (fun b y => store b (o.value (point b) y)) valid light a.γ_pos
      a.q_pos.le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) a.q_pos.le).trans a.unpredictable)
    exact ⟨ξ', after, fun s => close (s.play (next.game E o party)) fun _ _ => next.isTest_game ..⟩

end Steps
end OneQuantumParty
