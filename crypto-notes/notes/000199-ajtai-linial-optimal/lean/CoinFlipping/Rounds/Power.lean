import CoinFlipping.Rounds.Game

/-!
# The power of a coalition over a protocol

`P.power Q E` is the supremum of the probabilities with which `Q` can force the output into `E`. Two facts drive the
lower bound: a coalition can steer the first round toward a position where it is powerful, and a block of players can
be regarded as one player with a long message.
-/

noncomputable section

namespace CoinFlipping

open scoped ENNReal

variable {n N r : ℕ} {Msg Out Out' : Type} {Q Q' : Finset (Fin n)} {E : Out → Prop} {p q : ℝ}

/-- By changing its part of `x` to other messages of positive probability, `Q` can make the round satisfy `good`. -/
def CanSteer (μ : Fin n → PMF Msg) (Q : Finset (Fin n)) (good : (Fin n → Msg) → Prop) (x : Fin n → Msg) : Prop :=
  ∃ y ∈ fiber Q x, (∀ i, y i ∈ (μ i).support) ∧ good y

namespace Protocol

open Classical in
/-- The game in which `Q` wins if the output satisfies `E`. -/
def game (P : Protocol n r Msg Out) (Q : Finset (Fin n)) (E : Out → Prop) : Game n Msg :=
  ⟨P.message, Q, fun t i => (P.message t i).support, fun t => if E (P.output t) then 1 else 0⟩

/-- The value of that game. -/
def power (P : Protocol n r Msg Out) (Q : Finset (Fin n)) (E : Out → Prop) : ℝ := ((P.game Q E).value r []).toReal

variable {P : Protocol n r Msg Out}

theorem payoff_le_one (t : Transcript n Msg) : (P.game Q E).payoff t ≤ 1 := by
  dsimp only [game]
  split_ifs <;> simp

theorem power_nonneg : 0 ≤ P.power Q E := ENNReal.toReal_nonneg

theorem ofReal_power : ENNReal.ofReal (P.power Q E) = (P.game Q E).value r [] :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Game.value_le_one payoff_le_one r []))

theorem le_power_iff : p ≤ P.power Q E ↔ ENNReal.ofReal p ≤ (P.game Q E).value r [] := by
  rw [← ofReal_power, ENNReal.ofReal_le_ofReal_iff power_nonneg]

/-- Every probability below the power is achieved by a strategy. -/
theorem canForce_of_lt_power (h : p < P.power Q E) : P.CanForce Q E p := by
  classical
  rcases lt_or_ge p 0 with hp | hp
  · exact ⟨fun t _ i => (P.message t i).support_nonempty.choose,
      fun t _ i => (P.message t i).support_nonempty.choose_spec, hp.le.trans (prob_nonneg _ _)⟩
  obtain ⟨σ, allowed, wins⟩ := Game.exists_strategy (G := P.game Q E) (fun _ _ => PMF.support_nonempty _) payoff_le_one
    (((ENNReal.ofReal_lt_ofReal_iff (hp.trans_lt h)).2 h).trans_eq ofReal_power)
  refine ⟨σ, allowed, (ENNReal.ofReal_le_ofReal_iff (prob_nonneg _ _)).1 ?_⟩
  rw [ofReal_prob]
  exact wins.trans (expect_map _ P.output fun b => if E b then 1 else 0).ge

/-- The power is the supremum of the probabilities that strategies achieve. -/
theorem isLUB_power : IsLUB {p | P.CanForce Q E p} (P.power Q E) := by
  classical
  refine ⟨fun p ⟨σ, allowed, wins⟩ => wins.trans ?_, fun q hq => le_of_forall_lt_imp_le_of_dense fun p hp =>
    hq (canForce_of_lt_power hp)⟩
  rw [le_power_iff, ofReal_prob, outcome, expect_map]
  exact Game.expect_run_le_value (G := P.game Q E) allowed r

/-- The protocol with a function applied to its output. -/
def map (P : Protocol n r Msg Out) (g : Out → Out') : Protocol n r Msg Out' := ⟨P.message, fun t => g (P.output t)⟩

/-- More players and an easier goal give more power. -/
theorem power_map_le {g : Out → Out'} {E' : Out' → Prop} (hQ : Q' ⊆ Q) (hE : ∀ b, E' (g b) → E b) :
    (P.map g).power Q' E' ≤ P.power Q E := by
  suffices ∀ k t, ((P.map g).game Q' E').value k t ≤ (P.game Q E).value k t by
    rw [le_power_iff, ofReal_power]; exact this r []
  intro k
  induction k with
  | zero => intro t; by_cases h : E' (g (P.output t)) <;> simp [Game.value, game, map, h, hE]
  | succ k ih =>
    refine fun t => expect_mono fun x hx => iSup₂_le fun y hy => le_iSup₂_of_le y ⟨fiber_mono hQ hy.1, fun i _ => ?_⟩ (ih _)
    by_cases hi : i ∈ Q'
    · exact hy.2 i hi
    · rw [hy.1 i hi]; exact mem_support_independent.1 hx i

/-! ## The first round -/

/-- What is left of a protocol after a first round `y`. -/
def after (P : Protocol n (r + 1) Msg Out) (y : Fin n → Msg) : Protocol n r Msg Out :=
  ⟨fun t => P.message (y :: t), fun t => P.output (y :: t)⟩

/-- Suppose that with probability `q`, a part `Q'` of the coalition can steer the first round to where the coalition
has power `p`. Then it has power `p + q - 1` at the start. -/
theorem le_power_succ {P : Protocol n (r + 1) Msg Out} {good : (Fin n → Msg) → Prop} (hQ : Q' ⊆ Q)
    (first : q ≤ prob (independent (P.message [])) (CanSteer (P.message []) Q' good))
    (rest : ∀ y, good y → p ≤ (P.after y).power Q E) (hp : p ≤ 1) : p + q - 1 ≤ P.power Q E := by
  classical
  set s := prob (independent (P.message [])) (CanSteer (P.message []) Q' good)
  have product : s * p ≤ P.power Q E := by
    rw [le_power_iff, ENNReal.ofReal_mul (prob_nonneg _ _), ofReal_prob, ← expect_mul_const]
    refine expect_mono fun x _ => ?_
    split_ifs with h
    · obtain ⟨y, hy, possible, hgood⟩ := h
      refine le_iSup₂_of_le y ⟨fiber_mono hQ hy, fun i _ => possible i⟩ ?_
      rw [one_mul, List.nil_append, Game.value_cons]
      exact le_power_iff.1 (rest y hgood)
    · simp
  linarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 (show s ≤ 1 from prob_le_one _ _))]

/-- All the players together can force some output with certainty. -/
theorem exists_power_univ (P : Protocol n r Msg Out) : ∃ b, 1 ≤ P.power Finset.univ (· = b) := by
  induction r with
  | zero => exact ⟨P.output [], by simp [power, Game.value, game]⟩
  | succ r ih =>
    choose y hy using fun i => (P.message [] i).support_nonempty
    obtain ⟨b, hb⟩ := ih (P.after y)
    have := le_power_succ (P := P) (good := (· = y)) (Finset.Subset.refl Finset.univ)
      (prob_eq_one fun x _ => ⟨y, mem_fiber_univ, hy, rfl⟩).ge (fun _ h => h ▸ hb) le_rfl
    exact ⟨b, by linarith⟩

/-! ## A block of players is one player -/

/-- The protocol for `N` players, each of whom speaks for a block of the original ones. Each draws messages for
everyone, and only those for its own block are read. -/
def inBlocks (P : Protocol n r Msg Out) (block : Fin n → Fin N) : Protocol N r (Fin n → Msg) Out where
  message t _ := independent (P.message (t.map fun z i => z (block i) i))
  output t := P.output (t.map fun z i => z (block i) i)

/-- Whatever a set of blocks can do, so can a coalition that contains their players. -/
theorem power_inBlocks_le {block : Fin n → Fin N} {B : Finset (Fin N)} (h : ∀ i, block i ∈ B → i ∈ Q) :
    (P.inBlocks block).power B E ≤ P.power Q E := by
  suffices ∀ k t, ((P.inBlocks block).game B E).value k t ≤ (P.game Q E).value k (t.map fun z i => z (block i) i) by
    rw [le_power_iff, ofReal_power]; exact this r []
  intro k
  induction k with
  | zero => exact fun t => le_rfl
  | succ k ih =>
    intro t
    refine Game.value_succ_le _ (PMF.map_id _)
      (independent_map_select _ block) fun z hz y hy => ⟨fun i => y (block i) i, ⟨fun i hi => ?_, fun i _ => ?_⟩, ?_⟩
    · exact congrFun (hy.1 (block i) (mt (h i) hi)) i
    · refine mem_support_independent.1 (show y (block i) ∈ ((P.inBlocks block).message t (block i)).support from ?_) i
      by_cases hB : block i ∈ B
      · exact hy.2 _ hB
      · rw [hy.1 _ hB]; exact mem_support_independent.1 hz _
    · simpa using ih (t ++ [y])

end Protocol

end CoinFlipping
