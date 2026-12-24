import CoinFlipping.Rounds.Game

/-!
# Building protocols

`P.risk Q b` is the greatest probability of the output `b` when the players in `Q` may send anything at all. We bound it
for two ways of building a protocol: putting a round of uniform messages in front, and leaving the work to a committee.
-/

noncomputable section

namespace CoinFlipping

open Finset

variable {n k r : ℕ} {α : Type} [Fintype α] [Nonempty α]

theorem expect_independent_uniform {φ : (Fin n → α) → ℝ} (h : ∀ x, 0 ≤ φ x) :
    (expect (independent fun _ => PMF.uniformOfFintype α) fun x => ENNReal.ofReal (φ x)) =
      ENNReal.ofReal ((unif (Fin n → α)).ex φ) := by
  rw [expect, tsum_fintype, Law.ex_eq_sum_mass,
    ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (Law.mass_nonneg _ _) (h x)]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_mul (Law.mass_nonneg _ _), mass_unif, one_div,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
  simp [independent_apply, ENNReal.inv_pow]

namespace Protocol

/-- The game in which `Q` wants the output `b`, and may send any messages. -/
def freeGame (P : Protocol n r ℕ Bool) (Q : Finset (Fin n)) (b : Bool) : Game n ℕ :=
  ⟨P.message, Q, fun _ _ => Set.univ, fun t => if P.output t = b then 1 else 0⟩

/-- The value of that game. -/
def risk (P : Protocol n r ℕ Bool) (Q : Finset (Fin n)) (b : Bool) : ℝ := ((P.freeGame Q b).value r []).toReal

variable {P : Protocol n r ℕ Bool} {Q : Finset (Fin n)} {b : Bool}

theorem value_freeGame_le_one : (P.freeGame Q b).value r [] ≤ 1 :=
  Game.value_le_one (fun t => by dsimp only [freeGame]; split_ifs <;> simp) r []

theorem risk_nonneg : 0 ≤ P.risk Q b := ENNReal.toReal_nonneg

theorem ofReal_risk : ENNReal.ofReal (P.risk Q b) = (P.freeGame Q b).value r [] :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top value_freeGame_le_one)

theorem risk_le_iff {p : ℝ} (hp : 0 ≤ p) : P.risk Q b ≤ p ↔ (P.freeGame Q b).value r [] ≤ ENNReal.ofReal p := by
  rw [← ofReal_risk, ENNReal.ofReal_le_ofReal_iff hp]

theorem risk_le_one : P.risk Q b ≤ 1 := (risk_le_iff zero_le_one).2 (by simpa using value_freeGame_le_one)

/-- No strategy exceeds the risk. -/
theorem prob_le_risk (σ : Strategy Q ℕ) : prob (P.outcome σ) (· = b) ≤ P.risk Q b := by
  rw [← ENNReal.ofReal_le_ofReal_iff risk_nonneg, ofReal_risk, ofReal_prob, outcome, expect_map]
  exact Game.expect_run_le_value (G := P.freeGame Q b) (σ := σ) (fun _ _ _ => trivial) r

/-- The messages of the honest players are numbers up to `B`. -/
def MessagesUpTo (P : Protocol n r ℕ Bool) (B : ℕ) : Prop := ∀ t i, ∀ m ∈ (P.message t i).support, m ≤ B

/-- The protocol with no rounds and output `c`. -/
def const (n : ℕ) (c : Bool) : Protocol n 0 ℕ Bool := ⟨fun _ _ => PMF.pure 0, fun _ => c⟩

theorem risk_const (c : Bool) : (const n c).risk Q b = if c = b then 1 else 0 := by
  by_cases h : c = b <;> simp [risk, Game.value, freeGame, const, h]

/-- The players announce uniform elements `x i` of `α`, and then run `next x`. Except on a bad set of honest messages,
the risk is what it is afterward. -/
theorem exists_first_round {B : ℕ} (next : (Fin n → α) → Protocol n r ℕ Bool) (fits : Fintype.card α ≤ B + 1)
    (short : ∀ x, (next x).MessagesUpTo B) : ∃ P : Protocol n (r + 1) ℕ Bool, P.MessagesUpTo B ∧
    ∀ Q b (bad : (Fin n → α) → Prop) (p : ℝ), 0 ≤ p → (∀ x, ¬bad x → ∀ y ∈ fiber Q x, (next y).risk Q b ≤ p) →
      P.risk Q b ≤ p + (unif _).pr bad := by
  classical
  obtain ⟨write, injective, below⟩ : ∃ write : α → ℕ, write.Injective ∧ ∀ a, write a ≤ B :=
    ⟨fun a => Fintype.equivFin α a, Fin.val_injective.comp (Equiv.injective _),
      fun a => Nat.le_of_lt_succ ((Fin.is_lt _).trans_le fits)⟩
  obtain ⟨read, inverse⟩ := injective.hasLeftInverse
  let P : Protocol n (r + 1) ℕ Bool :=
    ⟨fun | [] => fun _ => (PMF.uniformOfFintype α).map write | y :: t => (next (read ∘ y)).message t,
     fun | [] => false | y :: t => (next (read ∘ y)).output t⟩
  refine ⟨P, ?_, fun Q b bad p hp later => ?_⟩
  · rintro (_ | ⟨y, t⟩) i m hm
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
      exact below a
    · exact short _ t i m hm
  have nonneg (x : Fin n → α) : 0 ≤ if bad x then 1 else p := by split_ifs; exacts [zero_le_one, hp]
  calc _ ≤ (unif _).ex fun x => if bad x then 1 else p := by
        rw [risk_le_iff (Law.ex_nonneg _ _ nonneg), ← expect_independent_uniform nonneg]
        show expect (independent fun _ => (PMF.uniformOfFintype α).map write) _ ≤ _
        rw [← independent_map _ fun _ => write, expect_map]
        refine expect_mono fun x _ => iSup₂_le fun y hy => ?_
        rw [List.nil_append, Game.value_cons]
        refine (risk_le_iff (P := next (read ∘ y)) (nonneg x)).1 ?_
        split_ifs with h
        · exact risk_le_one
        · exact later x h _ fun i hi => (congrArg read (hy.1 i hi)).trans (inverse _)
    _ ≤ _ := by rw [Law.ex_ite]; linarith [mul_nonneg ((unif _).pr_nonneg bad) hp]

/-- The protocol `P`, run by a committee while the messages of the other players are ignored. -/
def onCommittee [NeZero k] (P : Protocol k r ℕ Bool) (seat : Fin k ↪ Fin n) : Protocol n r ℕ Bool where
  message t i := P.message (t.map (· ∘ seat)) (Function.invFun seat i)
  output t := P.output (t.map (· ∘ seat))

theorem risk_onCommittee_le [NeZero k] (P : Protocol k r ℕ Bool) (seat : Fin k ↪ Fin n) :
    (P.onCommittee seat).risk Q b ≤ P.risk {s | seat s ∈ Q} b := by
  suffices ∀ j t, ((P.onCommittee seat).freeGame Q b).value j t ≤
      (P.freeGame {s | seat s ∈ Q} b).value j (t.map (· ∘ seat)) by
    rw [risk_le_iff risk_nonneg, ofReal_risk]; exact this r []
  intro j
  induction j with
  | zero => exact fun t => le_rfl
  | succ j ih =>
    intro t
    refine Game.value_succ_le _ (PMF.map_id _)
      ((independent_map_comp _ seat.injective).trans ?_)
      fun x _ y hy => ⟨y ∘ seat, ⟨fun s hs => hy.1 _ (by simpa [freeGame] using hs), fun _ _ => trivial⟩, ?_⟩
    · exact congrArg _ (funext fun s => congrArg (P.message _) (Function.leftInverse_invFun seat.injective s))
    · simpa using ih (t ++ [y])

end Protocol

end CoinFlipping
