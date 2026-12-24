import ThreeQueryLCC.Linear.Potential
import Shared.Probability.MarkovChain

/-!
# A summand that raises the potential (Lemma 6.7)

A triple of the summand `i` lets us trade one pair of columns for another with the same total:

    w i + w b = w a + w c.

If the last column is `b`, then we toss a coin to decide whether to trade. The passage from `i` to `c` is a step of a
Markov chain, and we draw the summand from a stationary law of that chain, so that Lemma 6.4 applies. Each trade gains
the one bit of the coin, and loses the confusion between `a` and `b`, which is small unless the sum is blurred.

The paper makes this computation twice, for binary codes and for other fields. Here it is made once.
-/

noncomputable section

namespace ThreeQueryLCC.Linear

open Finset Function Classical

variable {F V κ τ : Type} [AddCommGroup V]

/-- Disjoint ways to trade the summand `i` and the last column `old t` for `summand t` and the last column `new t`. -/
structure Trades (w : κ → V) (τ : Type) (i : κ) where
  old : τ ↪ κ
  new : τ ↪ κ
  summand : τ → κ
  ne : ∀ t, new t ≠ old t
  nonzero : ∀ t, w (summand t) ≠ 0
  total : ∀ t, w i + w (old t) = w (summand t) + w (new t)

namespace Trades

variable {w : κ → V} {i : κ} (T : Trades w τ i)

/-- The last column `A` after a trade, which is made if it is possible and the coin says so. -/
def lastAfter (b : κ) (coin : Bool) : κ := if coin then extend T.old T.new id b else b

/-- The summand `J` after the same trade. -/
def summandAfter (b : κ) (coin : Bool) : κ := if coin then extend T.old T.summand (fun _ => i) b else i

/-- A bound on the confusion between the two last columns of a trade, if no direction is blurred by more than `θ`.
A trade between equal columns may lose the whole bit. -/
def loss (θ : ℝ) (t : τ) : ℝ := if w (T.summand t) = w i then 1 else θ

/-- The probability that the last column is `new t` after the coin, times the number of columns. -/
def load (t : τ) : ℝ := if T.new t ∈ Set.range T.old then 1 else 3 / 2

/-- The rise in the potential that the trades guarantee, times the number of columns. -/
def gain [Fintype τ] (θ : ℝ) : ℝ := ∑ t, (1 - T.load t * T.loss θ t)

theorem keep_or_trade (b : κ) (coin : Bool) : (T.lastAfter b coin = b ∧ T.summandAfter b coin = i) ∨
    ∃ t, b = T.old t ∧ T.lastAfter b coin = T.new t ∧ T.summandAfter b coin = T.summand t := by
  cases coin
  · exact .inl ⟨rfl, rfl⟩
  by_cases h : ∃ t, T.old t = b
  · obtain ⟨t, rfl⟩ := h
    exact .inr ⟨t, by simp [lastAfter, summandAfter, T.old.injective.extend_apply]⟩
  · exact .inl (by simp [lastAfter, summandAfter, extend_apply' _ _ _ h])

/-- Where a trade is possible, the coin contributes one bit. -/
theorem le_entropy_lastAfter [Fintype τ] (b : κ) :
    (∑ t, if b = T.old t then 1 else 0) ≤ ((unif Bool).map (T.lastAfter b)).entropy := by
  by_cases h : ∃ t, b = T.old t
  · obtain ⟨t, rfl⟩ := h
    rw [Law.entropy_map_of_injective, Law.entropy_unif]
    · simp
    · have := T.ne t
      rintro (_ | _) (_ | _) <;> simp [lastAfter, T.old.injective.extend_apply, this, this.symm]
  · simpa only [not_exists.1 h, ite_false, sum_const_zero] using Law.entropy_nonneg _

/-- Someone who knows the last column after the trade has at most two candidates for the one before it. -/
theorem confusion_le_loss [Field F] [Module F V] [Fintype τ] {S : Law V} {θ : ℝ} (sharp : ∀ d ≠ 0, blur F S d ≤ θ)
    {β : Law κ} {a : κ} (h : ∀ b ∈ β.support, ∃ coin, T.lastAfter b coin = a) :
    confusion w S β ≤ ∑ t, (if a = T.new t then 1 else 0) * T.loss θ t := by
  have candidates (b) (hb : b ∈ β.support) : b = a ∨ ∃ t, b = T.old t ∧ a = T.new t := by
    obtain ⟨coin, rfl⟩ := h b hb
    exact (T.keep_or_trade b coin).imp (·.1.symm) fun ⟨t, old, new, _⟩ => ⟨t, old, new⟩
  by_cases ha : ∃ t, a = T.new t
  · obtain ⟨t, rfl⟩ := ha
    have two : β.support ⊆ {T.new t, T.old t} := fun b hb => by simpa using candidates b hb
    suffices confusion w S β ≤ T.loss θ t by simpa
    unfold loss
    split_ifs with equal
    · simpa [card_pair (T.ne t)] using confusion_le w S two
    · have ne : w (T.new t) ≠ w (T.old t) := by grind [T.total t]
      exact (confusion_le_blur w S two ne).trans (sharp _ (sub_ne_zero.2 ne))
  · have one : β.support ⊆ {a} := fun b hb => by simpa [not_exists.1 ha] using candidates b hb
    simpa [not_exists.1 ha] using confusion_le w S one

theorem sum_pr_lastAfter [Fintype κ] (t : τ) :
    (∑ b, (unif Bool).ex fun coin => if T.lastAfter b coin = T.new t then 1 else 0) = T.load t := by
  have traded (b) : (if extend T.old T.new id b = T.new t then 1 else 0 : ℝ) =
      (if b = T.old t then 1 else 0) + if b = T.new t then 2 * T.load t - 2 else 0 := by
    by_cases h : ∃ s, T.old s = b
    · obtain ⟨s, rfl⟩ := h
      have load (eq : T.old s = T.new t) : T.load t = 1 := ite_eq_left ⟨s, eq⟩
      simp +contextual [T.old.injective.extend_apply, load]
    · have load (eq : b = T.new t) : T.load t = 3 / 2 := ite_eq_right (eq ▸ h)
      rw [extend_apply' _ _ _ h, id, ite_eq_right fun eq : b = T.old t => h ⟨t, eq.symm⟩, zero_add]
      exact ite_congr rfl (fun eq => by norm_num [load eq]) fun _ => rfl
  simp [ex_unif_bool, lastAfter, traded, ← sum_div, sum_add_distrib]
  ring

/-- On average over the last column and the coin, the trades gain what `gain` says. -/
theorem gain_le [Fintype κ] [Nonempty κ] [Fintype τ] (θ : ℝ) :
    T.gain θ / Fintype.card κ ≤ (unif κ).ex fun b => ((unif Bool).map (T.lastAfter b)).entropy -
      (unif Bool).ex fun coin => ∑ t, (if T.lastAfter b coin = T.new t then 1 else 0) * T.loss θ t := by
  refine le_trans (le_of_eq ?_) (Law.ex_mono _ fun b => sub_le_sub_right (T.le_entropy_lastAfter b) _)
  simp only [ex_unif κ, Law.ex_sum, Law.ex_mul_const, ← sum_sub_distrib]
  rw [sum_comm, gain]
  congr 1
  exact sum_congr rfl fun t _ => by rw [sum_sub_distrib, ← sum_mul, sum_pr_lastAfter]; simp

end Trades

/-- **Lemma 6.7**, and the construction of `I` in the proof of Theorem 6.8. If `S` is blurred in no direction and every
nonzero column has trades that gain `g`, then some random summand raises the potential by `g / n`. -/
theorem exists_summand [Field F] [Module F V] [Fintype κ] [Nonempty κ] [Fintype τ] {w : κ → V} {S : Law V} {θ g : ℝ}
    (nonzero : ∃ i, w i ≠ 0) (sharp : ∀ d ≠ 0, blur F S d ≤ θ)
    (trades : ∀ i, w i ≠ 0 → ∃ T : Trades w τ i, g ≤ T.gain θ) :
    ∃ π, potential w S + g / Fintype.card κ ≤ potential w (addColumn w S π) := by
  let U := {i // w i ≠ 0}
  have : Nonempty U := nonempty_subtype.2 nonzero
  choose T gains using fun i : U => trades i i.2
  -- The random indices.
  let J (i : U) (b : κ) (coin : Bool) : U :=
    ⟨(T i).summandAfter b coin, by grind [(T i).keep_or_trade b coin, (T i).nonzero]⟩
  have total (i : U) (b coin) : w i + w b - w ((T i).lastAfter b coin) = w (J i b coin) := by
    obtain ⟨last, summand⟩ | ⟨t, rfl, last, summand⟩ := (T i).keep_or_trade b coin <;>
      simp [J, last, summand, (T i).total]
  obtain ⟨π, stationary⟩ := Law.exists_isStationary fun i => (unif κ).bind fun b => (unif Bool).map (J i b)
  let ν := (π.prod (unif κ)).prod (unif Bool)
  let A (ω : (U × κ) × Bool) : κ := (T ω.1.1).lastAfter ω.1.2 ω.2
  replace stationary := congrArg (Law.map · fun i : U => w i) stationary
  have rise := le_potential_addColumn w S (ν := ν) (π := π) (w ·) (·.1.1) A (·.1.2) (Law.prod_map_fst _ _)
    ((ν.map_congr fun ω => total _ _ _).trans stationary)
  refine ⟨π.map Subtype.val, le_trans ?_ rise⟩
  -- The two entropies.
  have loss := ν.ex_mono_support fun ω hω => (T ω.1.1).confusion_le_loss sharp (a := A ω)
    (β := (ν.cond fun ω' => (ω'.1.1, A ω') = (ω.1.1, A ω)).map (·.1.2)) fun b hb => by
      obtain ⟨ω', mem, rfl⟩ := Law.mem_support_map.1 hb
      have possible : 0 < ν.pr fun ω' => (ω'.1.1, A ω') = (ω.1.1, A ω) := Law.pr_pos_iff.2 ⟨ω, hω, rfl⟩
      obtain ⟨summand, last⟩ := Prod.mk.inj ((Law.mem_support_cond possible).1 mem).2
      exact ⟨ω'.2, summand ▸ last⟩
  have gain := π.const_le_ex fun i =>
    (div_le_div_of_nonneg_right (gains i) (Nat.cast_nonneg (Fintype.card κ))).trans ((T i).gain_le θ)
  have coin : (ν.condEntropy A fun ω => (ω.1.1, ω.1.2)) = _ := Law.condEntropy_prod_fst _ _ A
  simp only [Law.ex_sub] at gain
  rw [add_sub_assoc, coin]
  exact add_le_add le_rfl (gain.trans (sub_le_sub_left loss _))

end ThreeQueryLCC.Linear
