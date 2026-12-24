import OneQuantumParty.Surprises.Reading
import OneQuantumParty.Decoys.Reading
import OneQuantumParty.Attack.Strategies
import OneQuantumParty.Attack.Queries
import OneQuantumParty.Attack.Parameters

/-!
# One phase of the attack (Section 5 and Figure 2)

Before each query of the parties, Eve reads the surprises truthfully, which brings the weights down to `p`. Then she
reads with decoys, which brings them down to `q`. After that the query nearly preserves the picture.
-/

noncomputable section
namespace OneQuantumParty
open Finset Shared.Quantum Cryptography
variable {X Y B Q M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype Q] {n range : ℕ}

theorem Parameters.p_pos (a : Parameters n range) : 0 < a.p := a.q_pos.trans_le a.q_le_p

theorem Parameters.T_pos (a : Parameters n range) : 0 < a.T :=
  Nat.pos_of_ne_zero fun h => absurd a.enough_queries (by simp [h])

namespace Picture
variable (a : Parameters n (Fintype.card Y)) {ξ : Picture X Y B Q} {k m : ℕ} {S : View X Y B → Finset X} {c ε : ℝ}

/-- The bound on Eve's loss when the parties have `m` queries to go. Its three terms are the errors of the phases to
come, the chance that she runs out of queries, and the part of the error of reading the next surprises that depends on
Ψ. -/
def allowance (ξ : Picture X Y B Q) (m : ℕ) : ℝ :=
  13 * a.γ * m * mass ξ.alice + ξ.cost a.q View.queried / a.T + n / (a.γ ^ 3 * a.p) * ξ.exposure

theorem spent_mul_mass_le_cost {q : ℝ} (hq : 0 ≤ q) : ξ.spent * mass ξ.alice ≤ ξ.cost q S :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => Law.pr_nonneg _ _) hq))
    (mass_nonneg _)

theorem allowance_nonneg : 0 ≤ ξ.allowance a m := by
  have := a.γ_pos
  have := a.p_pos
  have := mass_nonneg ξ.alice
  have : 0 ≤ ξ.cost a.q View.queried := le_trans (by positivity) (spent_mul_mass_le_cost a.q_pos.le)
  have : 0 ≤ ξ.exposure := sum_nonneg fun _ _ => mul_nonneg (Law.pr_nonneg _ _) (influence_nonneg _ _)
  unfold allowance
  positivity

/-- One more point of Bob's costs Eve `1 / q` queries, which is at most the fraction `γ` of her budget. -/
theorem cost_le_of_one_more (one : ∀ v, (S v \ v.queried).card ≤ 1) :
    ξ.cost a.q S / a.T ≤ ξ.cost a.q View.queried / a.T + a.γ * mass ξ.alice := by
  have more : ∑ x ∈ ξ.unread, ξ.weight S x ≤ ∑ x ∈ ξ.unread, ξ.weight View.queried x + a.γ * a.q * a.T := by
    refine le_trans ?_ (add_le_add le_rfl ((ξ.views.ex_const 1).trans_le a.enough_queries))
    simp only [weight, ← Law.ex_card_filter, ← Law.ex_add]
    refine Law.ex_mono _ fun v => ?_
    have cover : ξ.unread.filter (· ∈ S v) ⊆ ξ.unread.filter (· ∈ v.queried) ∪ S v \ v.queried := fun x => by
      simp only [mem_union, mem_filter, mem_sdiff]
      tauto
    exact_mod_cast (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left (one v) _))
  have := a.q_pos
  have : (0 : ℝ) < a.T := by exact_mod_cast a.T_pos
  have := mass_nonneg ξ.alice
  calc _ ≤ (ξ.spent + (∑ x ∈ ξ.unread, ξ.weight View.queried x + a.γ * a.q * a.T) / a.q) * mass ξ.alice / a.T := by
        unfold cost; gcongr
    _ = _ := by unfold cost; field_simp; ring

/-- **Lemma 10.7.** Just after a query the weights are at most `q`, and so Ψ is at most `n q`. -/
theorem AfterQuery.allowance_le {ξ' : Picture X Y B Q} (h : ξ.AfterQuery ξ' k a.T S) (light : ξ.Light S a.q)
    (hk : k + 1 ≤ n) : ξ'.allowance a m ≤ (13 * a.γ * m + a.γ) * mass ξ.alice + ξ.cost a.q S / a.T := by
  have := a.γ_pos
  have := a.p_pos
  have := a.q_pos
  have := mass_nonneg ξ.alice
  have unread : ξ'.unread = ξ.unread := by rw [unread, h.record_eq, unread]
  have light' : ξ'.Light View.queried a.q := fun x hx => (h.weight_le x).trans (light x (unread ▸ hx))
  have exposure : n / (a.γ ^ 3 * a.p) * ξ'.exposure ≤ a.γ * mass ξ.alice :=
    calc _ ≤ n / (a.γ ^ 3 * a.p) * (a.q * (n * mass ξ.alice)) := by
          gcongr
          exact (light'.sum_influence_le h.valid a.q_pos.le).trans (by rw [h.mass_eq]; gcongr)
      _ = n ^ 2 * a.q / (a.γ ^ 3 * a.p) * mass ξ.alice := by ring
      _ ≤ a.γ ^ 4 * a.p / (a.γ ^ 3 * a.p) * mass ξ.alice := by gcongr ?_ / _ * _; exact a.surprising
      _ = _ := by field_simp
  have cost : ξ'.cost a.q View.queried / a.T ≤ ξ.cost a.q S / a.T := by
    simp only [cost, spent, unread, h.record_eq, h.mass_eq]
    gcongr with x
    exact h.weight_le x
  rw [allowance, h.mass_eq]
  linarith

variable [Nonempty K] {game : Game X Y B Q M K}

/-- If Eve wins from all light pictures, then she wins wherever she can lighten the picture. When she has run out of
queries, the cost pays for giving up. -/
theorem Lightens.wins {eve : Law (QueryAlg X Y (Picture X Y B Q))} {next : Law (Picture X Y B Q)} {θ ε' error : ℝ}
    (lightens : ξ.Lightens next k a.T a.q S θ) (leads : ξ.Leads eve next a.T ε' error)
    (test : ∀ O g b, IsTest (game O g b)) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (wins : ∀ ξ' : Picture X Y B Q, ξ'.Valid k a.T → ξ'.Light S θ →
      ξ'.Wins game a.T ε (c * mass ξ'.alice + ξ'.cost a.q S / a.T)) :
    ξ.Wins game a.T (ε + ε') (c * mass ξ.alice + ξ.cost a.q S / a.T + error) := by
  have hT : (0 : ℝ) < a.T := by exact_mod_cast a.T_pos
  refine (leads.wins test hε (ℓ := fun ξ' => c * mass ξ'.alice + ξ'.cost a.q S / a.T) fun ξ' h => ?_).mono le_rfl ?_
  · rcases (lightens.valid ξ' h).spent.lt_or_eq with left | out
    · exact wins ξ' (lightens.valid ξ' h) (lightens.light ξ' h left)
    · refine (wins_mass test out.le hε).mono le_rfl (le_add_of_nonneg_of_le (mul_nonneg hc (mass_nonneg _)) ?_)
      rw [le_div_iff₀' hT, ← out]
      exact spent_mul_mass_le_cost a.q_pos.le
  · rw [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, lightens.mass_eq]
    gcongr
    exact lightens.cost_le

/-- Step 4 of the attack: if Eve wins when the weights are at most `q`, then she wins when they are at most `p`. -/
theorem wins_by_decoys (test : ∀ O g b, IsTest (game O g b)) (hk : k ≤ n) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (one : ∀ v, (S v \ v.queried).card ≤ 1)
    (wins : ∀ ξ : Picture X Y B Q, ξ.Valid k a.T → ξ.Light S a.q →
      ξ.Wins game a.T ε (c * mass ξ.alice + ξ.cost a.q S / a.T))
    (ξ : Picture X Y B Q) (valid : ξ.Valid k a.T) (light : ξ.Light View.queried a.p) :
    ξ.Wins game a.T (ε + a.J * a.p) ((c + 5 * a.γ) * mass ξ.alice + ξ.cost a.q View.queried / a.T) := by
  obtain ⟨eve, next, lightens, leads⟩ := read_with_decoys valid hk a.T_pos light a.p_pos.le a.q_pos a.γ_pos S a.J
  refine (lightens.wins a leads test hc hε wins).mono le_rfl ?_
  have := a.γ_pos
  have overlap : 2 * n * a.J * a.p ≤ 2 * a.γ := by
    linarith [a.unnoticed, mul_le_of_le_one_left a.γ_pos.le a.γ_le_one]
  have information : (n * entropyRate n a.T (Fintype.card Y) + 1) / (2 * a.γ * (a.J + 1)) ≤ a.γ := by
    rw [div_le_iff₀ (by positivity)]
    linarith [a.enough_decoys]
  linarith [ξ.cost_le_of_one_more a one,
    mul_le_mul_of_nonneg_right (add_le_add overlap information) (mass_nonneg ξ.alice)]

/-- Step 2 of the attack: if Eve wins when the weights are at most `p`, then she wins when Ψ is small. -/
theorem wins_by_surprises (test : ∀ O g b, IsTest (game O g b)) (hk : k ≤ n) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (wins : ∀ ξ : Picture X Y B Q, ξ.Valid k a.T → ξ.Light View.queried a.p →
      ξ.Wins game a.T ε (c * mass ξ.alice + ξ.cost a.q View.queried / a.T)) (valid : ξ.Valid k a.T) :
    ξ.Wins game a.T ε
      ((c + 3 * a.γ) * mass ξ.alice + ξ.cost a.q View.queried / a.T + n / (a.γ ^ 3 * a.p) * ξ.exposure) := by
  obtain ⟨eve, next, lightens, leads⟩ := read_surprises valid hk a.n_pos a.q_pos a.q_le_p a.γ_pos
  exact (lightens.wins a leads test hc hε wins).mono (add_zero ε).le (by linarith)

end Picture

/-- The claim of the induction: after `k` queries of the parties and with `m` to go, Eve wins from every picture. -/
def Won (a : Parameters n (Fintype.card Y)) (game : Game X Y B Q M K) (k m : ℕ) : Prop :=
  ∀ ξ : Picture X Y B Q, ξ.Valid k a.T → ξ.Wins game a.T (m * (a.J * a.p)) (ξ.allowance a m)

/-- **One phase.** Let `game` consist of one query and then `rest`, and let the query nearly preserve light pictures. If
Eve wins the rest, then she wins the game. -/
theorem Won.phase [Nonempty K] {a : Parameters n (Fintype.card Y)} {game rest : Game X Y B Q M K} {k m : ℕ}
    (won : Won a rest (k + 1) m) (test : ∀ O g b, IsTest (game O g b)) (hk : k + 1 ≤ n)
    {S : View X Y B → Finset X} (one : ∀ v, (S v \ v.queried).card ≤ 1)
    (query : ∀ ξ : Picture X Y B Q, ξ.Valid k a.T → ξ.Light S a.q → ∃ ξ', ξ.AfterQuery ξ' k a.T S ∧
      ∀ s : Strategy X Y M K, ξ.ex (s.afterQuery.play game) ≤ ξ'.ex (s.play rest) + 4 * a.γ * mass ξ.alice) :
    Won a game k (m + 1) := by
  have := a.γ_pos
  have := a.p_pos
  have below_q (ξ : Picture X Y B Q) (valid : ξ.Valid k a.T) (light : ξ.Light S a.q) :
      ξ.Wins game a.T (m * (a.J * a.p)) ((13 * a.γ * m + 5 * a.γ) * mass ξ.alice + ξ.cost a.q S / a.T) := by
    obtain ⟨ξ', after, close⟩ := query ξ valid light
    obtain ⟨σ, admissible, loss⟩ := won ξ' after.valid
    refine ⟨_, (after.record_eq ▸ admissible).afterQuery (by positivity), (σ.ex_mono close).trans ?_⟩
    rw [Law.ex_add, Law.ex_const]
    linarith [after.allowance_le a (m := m) light hk]
  have below_p := Picture.wins_by_decoys a test (by omega) (by positivity) (by positivity) one below_q
  intro ξ valid
  refine (Picture.wins_by_surprises a test (by omega) (by positivity) (by positivity) below_p valid).mono ?_ ?_
  · push_cast; linarith
  · rw [Picture.allowance]; push_cast; linarith

end OneQuantumParty
