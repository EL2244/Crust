import OTCombiners.Candidates.Exchange
import Shared.Cryptography.Ideal.Presampling
/-!
# One ideal OT at one length hides the two secrets

This is the main part of the proof of Lemma 5.3. An attacker with few queries wins one game with probability little more
than `1 / 2`, even given the answers from many earlier games with the same oracle. So it rarely wins all the games, and
hence very few oracles let it win noticeably more than half of the time. Where the paper counts the games that are won
(Lemma 5.4), we bound the probability that all are won, which is a moment of the success probability.
-/
noncomputable section
namespace OTCombiners
open Cryptography

/-- Two runs agree until one of them asks a query on which the oracles differ. -/
theorem run_eq_or_asked {Q R α : Type} {O O' : Q → R} {bad bad' : Q → Prop}
    (same : ∀ q, ¬ bad' q → ¬ bad q → O' q = O q) (A : QueryAlg Q R α) :
    A.run O' = A.run O ∨ (∃ q ∈ A.asked O, bad q) ∨ ∃ q ∈ A.asked O', bad' q := by
  induction A with
  | ret => exact .inl rfl
  | ask q k ih =>
    by_cases h : bad q
    · exact .inr (.inl ⟨q, List.mem_cons_self, h⟩)
    by_cases h' : bad' q
    · exact .inr (.inr ⟨q, List.mem_cons_self, h'⟩)
    simpa [same q h' h, h, h'] using ih (O q)

variable {n q : ℕ}

/-- Fresh coins are unlikely to be mentioned in a short list of queries. -/
theorem pr_mentioned_le (l : List (Query n)) :
    (unif (Tape n)).pr (fun r => ∃ x ∈ l, x.coins = some r) ≤ l.length / 2 ^ n := by
  classical
  calc _ = (unif (Tape n)).pr (· ∈ (l.filterMap Query.coins).toFinset) := Law.pr_congr _ fun r => by simp
    _ = (l.filterMap Query.coins).toFinset.card / (2 : ℝ) ^ n := by rw [pr_unif_mem]; simp
    _ ≤ _ := by gcongr; exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

/-- The attacker `D`, as the party `p`, guesses the hidden bit of the execution `e`. -/
def winsGame (D : View → QueryAlg (Query n) Bitstring Bool) (p : Party) (e : Inputs n) (O : Query n → Bitstring) :
    Bool :=
  (D (idealView O p e)).run O = e.hiddenFrom p

/-- **One game.** Given any `R` earlier answers, an attacker with `q` queries has advantage `O((R + q) / 2 ^ n)`. -/
theorem one_game {D : View → QueryAlg (Query n) Bitstring Bool} (few : ∀ v, (D v).AtMost q) (p : Party) {R : ℕ}
    {earlier : List (Query n × Bitstring)} (short : earlier.length ≤ R) :
    ((unif (IdealOT n)).ex fun π => (unif (Inputs n)).pr fun e =>
        Agrees (π.answer False) earlier ∧ winsGame D p e (π.answer False)) ≤
      (1 / 2 + 2 * ((R + q) / 2 ^ n)) * (unif (IdealOT n)).pr fun π => Agrees (π.answer False) earlier := by
  classical
  -- An outcome consists of the oracle, the execution and the coins of a decoy.
  let Ω := IdealOT n × Inputs n × Tape n
  let Agree (o : Ω) := Agrees (o.1.answer False) earlier
  let Win (o : Ω) := winsGame D p o.2.1 (o.1.answer False) = true
  let queries (π : IdealOT n) (e) := earlier.map Prod.fst ++ (D (idealView (π.answer False) p e)).asked (π.answer False)
  let Hit (o : Ω) := Agree o ∧ ∃ x ∈ queries o.1 o.2.1, x.coins = some o.2.2
  let relabel (o : Ω) : Ω := (o.1, o.2.1.decoy o.2.2 p, (o.2.1.secretFrom p).2)
  let exchange (o : Ω) : Ω := (o.1.exchange o.2.1 o.2.2 p, (relabel o).2)
  have invariant {f : Ω → Ω} (h : Function.Involutive f) := pr_unif_comp (law_bijective h.bijective)
  have relabelled := invariant (f := relabel) fun o => by simp [relabel]
  have exchanged := invariant (f := exchange) fun o => by simp [exchange, relabel]
  -- The decoy is independent of everything else, so it is rarely mentioned.
  have rare : (unif Ω).pr Hit ≤ (R + q) / 2 ^ n * (unif (IdealOT n)).pr fun π => Agrees (π.answer False) earlier := by
    rw [pr_unif_prod, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun π => ?_
    split_ifs with agree
    · rw [pr_unif_prod, mul_one]
      refine Law.ex_le_const _ fun e => (Law.pr_mono _ fun _ h => h.2).trans ((pr_mentioned_le (queries π e)).trans ?_)
      have : (queries π e).length ≤ R + q := by
        simpa [queries] using Nat.add_le_add short ((few _).length_le _)
      gcongr
      exact_mod_cast this
    · rw [mul_zero, Law.pr_eq_zero _ fun _ h => agree h.1]
  -- Unless the secret or the decoy is mentioned, the exchange turns a win into a loss.
  have cases (o : Ω) (h : Agree o ∧ Win o) :
      Hit o ∨ Hit (relabel o) ∨ Hit (exchange o) ∨ Agree (exchange o) ∧ ¬ Win (exchange o) := by
    obtain ⟨π, e, r⟩ := o
    refine or_iff_not_imp_left.2 fun decoy => or_iff_not_imp_left.2 fun secret => ?_
    have agree : Agree (exchange (π, e, r)) := fun x hx =>
      have old {e} : x.1 ∈ queries π e := List.mem_append_left _ (List.mem_map_of_mem hx)
      (π.answer_exchange e r p (fun hit => secret ⟨h.1, _, old, hit⟩) fun hit => decoy ⟨h.1, _, old, hit⟩).trans
        (h.1 x hx)
    rcases run_eq_or_asked (O := π.answer False) (O' := (π.exchange e r p).answer False)
      (fun _ => π.answer_exchange e r p) (D (idealView (π.answer False) p e)) with same | ⟨x, hx, hit⟩ | ⟨x, hx, hit⟩
    · exact .inr ⟨agree, by simpa [Win, winsGame, exchange, relabel, IdealOT.view_exchange, same] using h.2⟩
    · exact (decoy ⟨h.1, x, List.mem_append_right _ hx, hit⟩).elim
    · exact .inl ⟨agree, x, List.mem_append_right _ (π.view_exchange e r p ▸ hx), hit⟩
  have union := ((unif Ω).pr_le_add cases).trans <| add_le_add le_rfl <|
    (Law.pr_or_le _ _ _).trans <| add_le_add le_rfl (Law.pr_or_le _ _ _)
  rw [relabelled Hit, exchanged Hit, exchanged fun o => Agree o ∧ ¬ Win o] at union
  have total := ((unif Ω).pr_and_add_pr_and_not Agree Win).trans
    (pr_unif_fst fun π : IdealOT n => Agrees (π.answer False) earlier)
  calc _ = (unif Ω).pr fun o => Agree o ∧ Win o := by
        rw [pr_unif_prod]
        exact Law.ex_congr _ fun π => (pr_unif_fst _).symm
    _ ≤ _ := by linarith [(unif Ω).pr_nonneg Hit]

variable {Coins : Type} (coins : Law Coins) {D : Coins → View → QueryAlg (Query n) Bitstring Bool}

variable (D) in
/-- The probability that a randomized attacker wins, when the ideal OT is `π`. -/
def successRate (p : Party) (π : IdealOT n) : ℝ :=
  coins.ex fun r => (unif (Inputs n)).pr fun e => winsGame (D r) p e (π.answer False)

/-- **Many games.** The left side is the probability of winning `k` games with the same oracle. -/
theorem many_games (few : ∀ r v, (D r v).AtMost q) (p : Party) (k : ℕ) :
    ((unif (IdealOT n)).ex fun π => successRate coins D p π ^ k) ≤
      (1 / 2 + 2 * (((k * (q + 2) : ℕ) + q) / 2 ^ n)) ^ k := by
  classical
  refine ex_pr_pow_le (μ := law fun π : IdealOT n => π.answer False) (coins := coins.prod (unif (Inputs n)))
    (win := fun x => winsGame (D x.1) p x.2) (T := q + 2) (P := k * (q + 2)) (fun (r, e) => ?_)
    (fun earlier short possible => ?_) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · exact ((HasQueries.query (Query.msg none e.request)).bind fun u =>
      (HasQueries.query (Query.msg (some (fit u)) e.reply)).bind fun y =>
        (few r (e.view n p [u, y])).hasQueries.map fun b => decide (b = e.hiddenFrom p)).mono (by omega)
  · rw [given, Law.ex_cond possible.pos, div_le_iff₀ possible.pos]
    refine le_trans (le_of_eq ?_) (coins.ex_le_const fun r => one_game (few r) p short)
    rw [ex_law, Law.ex_comm]
    refine Law.ex_congr _ fun π => ?_
    split_ifs with agree <;> simp [agree, Law.pr_prod]

/-- An attacker has advantage `1 / g` for at most a fraction `2 ^ (-a)` of the oracles, as long as `g`, `a` and the
number of its queries are small compared with `2 ^ n`. -/
theorem rarely_wins (few : ∀ r v, (D r v).AtMost q) (p : Party) {g a : ℕ} (pos : 0 < g)
    (small : 8 * g * (g * a * (q + 2) + q) ≤ 2 ^ n) :
    ((unif (IdealOT n)).pr fun π => 1 / 2 + 1 / (g : ℝ) ≤ successRate coins D p π) ≤ 1 / 2 ^ a := by
  have hg : (1 : ℝ) ≤ g := by exact_mod_cast pos
  have nonneg (π) : 0 ≤ successRate coins D p π := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have slack : 2 * ((((g * a * (q + 2) : ℕ) : ℝ) + q) / 2 ^ n) ≤ 1 / (g : ℝ) / 4 := by
    have : (8 * g * ((g * a * (q + 2) : ℕ) + q) : ℝ) ≤ 2 ^ n := by exact_mod_cast small
    rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have bernoulli : 2 ≤ (1 + 1 / (g : ℝ)) ^ g := by
    have := one_add_mul_le_pow (a := 1 / (g : ℝ)) (le_trans (by norm_num) (by positivity : 0 ≤ 1 / (g : ℝ))) g
    rwa [mul_one_div_cancel (by positivity), one_add_one_eq_two] at this
  have γ0 : 0 < 1 / (g : ℝ) := by positivity
  have γ1 : 1 / (g : ℝ) ≤ 1 := div_le_one_of_le₀ hg (by positivity)
  generalize 1 / (g : ℝ) = γ at *
  calc _ ≤ (unif (IdealOT n)).pr fun π => (1 / 2 + γ) ^ (g * a) ≤ successRate coins D p π ^ (g * a) :=
        Law.pr_mono _ fun π h => by gcongr
    _ ≤ (1 / 2 + γ / 4) ^ (g * a) / (1 / 2 + γ) ^ (g * a) := by
        refine (Law.pr_ge_le _ (fun π => pow_nonneg (nonneg π) _) (by positivity)).trans ?_
        exact div_le_div_of_nonneg_right ((many_games coins few p _).trans (by gcongr)) (by positivity)
    _ ≤ 1 / 2 ^ a := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc _ ≤ (1 / 2 + γ / 4) ^ (g * a) * ((1 + γ) ^ g) ^ a := by gcongr
          _ = ((1 / 2 + γ / 4) * (1 + γ)) ^ (g * a) := by rw [← pow_mul, mul_pow]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith only [γ0, γ1]) _

end OTCombiners
