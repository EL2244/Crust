import CoinFlipping.Agreement.Deterministic
import CoinFlipping.Rounds.Power

/-!
# Forcing the defeating pattern

In an auxiliary broadcast protocol, each player announces what it would do under every failure pattern. The
announcements define a deterministic protocol, and the output is a pattern that defeats it. A coalition that can force
this output to be `F` can, together with the faulty blocks of `F`, defeat the original protocol.
-/

noncomputable section

namespace CoinFlipping

open Finset
open scoped Classical

variable {n m r : ℕ} {Msg α β : Type}

theorem Agreed.congr {Q : Finset (Fin n)} {input : Fin n → Bool} {output output' : Fin n → Option Bool}
    (h : Agreed Q input output) (same : ∀ i ∉ Q, output i = output' i) : Agreed Q input output' :=
  ⟨fun i hi => same i hi ▸ h.termination i hi, fun i hi j hj => same i hi ▸ same j hj ▸ h.agreement i hi j hj,
    fun b hb i hi => same i hi ▸ h.validity b hb i hi⟩

/-- A random function with an independent entry, drawn from `μ a`, for each `a` in `S`. -/
def randomEntries (S : Finset α) (μ : α → PMF β) : PMF (α → β) :=
  (independent fun a : S => μ a).map fun z a => if h : a ∈ S then z ⟨a, h⟩ else (μ a).support_nonempty.choose

theorem expect_randomEntries {S : Finset α} (μ : α → PMF β) {a : α} (h : a ∈ S) (φ : β → ENNReal) :
    (expect (randomEntries S μ) fun z => φ (z a)) = expect (μ a) φ := by
  simpa [randomEntries, h] using congrArg (expect · φ) (independent_map_apply (fun a : S => μ a) ⟨a, h⟩)

/-- What a player would send, and what it would output, for each history. -/
structure Table (n : ℕ) (Msg : Type) where
  send : History n Msg → Fin n → Msg
  decide : History n Msg → Option Bool

namespace Network

variable (W : Network n m Msg) (P : AgreementProtocol n Msg) (hm : 4 * r + 3 ≤ m)

/-- The table of player `i` in round `k` of the transcript `t`. -/
def table (t : Transcript n (Table n Msg)) (k : ℕ) : Fin n → Table n Msg :=
  t[k]?.getD fun _ => ⟨fun _ _ => W.silence, fun _ => none⟩

/-- The execution that the tables so far determine under the pattern `F`. -/
def simulate (F : Pattern m r) (t : Transcript n (Table n Msg)) : Transcript n (Fin n → Msg) :=
  W.execution (fun k i => (W.table t k i).send) F t.length

/-- The auxiliary broadcast protocol. Its last round supplies the players' outputs. -/
def auxiliary : Protocol n (r + 1) (Table n Msg) (Pattern m r) where
  message t i :=
    let histories := univ.image fun F : Pattern m r => history (F.input ∘ W.block) (W.simulate F t) i
    (randomEntries histories (P.send i)).bind fun send => (randomEntries histories (P.decide i)).map (⟨send, ·⟩)
  output t := (W.exists_defeating_pattern (fun k i => (W.table t k i).send) (fun i => (W.table t r i).decide) hm).choose

/-- The attack on the original protocol, as a game. The payoff is the probability that agreement fails. -/
def attack (F : Pattern m r) (Q : Finset (Fin n)) : Game n (Fin n → Msg) where
  honest t i := P.send i (history (F.input ∘ W.block) t i)
  coalition := W.corrupted F Q
  allowed _ _ := Set.univ
  payoff t := expect (independent fun i => P.decide i (history (F.input ∘ W.block) t i)) fun output =>
    if ¬Agreed (W.corrupted F Q) (F.input ∘ W.block) output then 1 else 0

variable {W P hm} {F : Pattern m r} {Q : Finset (Fin n)} {t : Transcript n (Table n Msg)}

theorem execution_append (y : Fin n → Table n Msg) :
    W.execution (fun k i => (W.table (t ++ [y]) k i).send) F t.length = W.simulate F t :=
  execution_congr rfl fun l hl => ⟨by simp [table, List.getElem?_append_left hl], rfl⟩

theorem simulate_append (y : Fin n → Table n Msg) : W.simulate F (t ++ [y]) = W.simulate F t ++
    [W.deliver F t.length fun i => (y i).send (history (F.input ∘ W.block) (W.simulate F t) i)] := by
  rw [simulate, List.length_append, List.length_singleton, execution, execution_append]
  simp [table]

/-- The entries at the actual histories are distributed as the real messages. -/
theorem send_entries : ((independent ((W.auxiliary P hm).message t)).map
      fun x i => (x i).send (history (F.input ∘ W.block) (W.simulate F t) i)) =
    independent fun i => P.send i (history (F.input ∘ W.block) (W.simulate F t) i) := by
  rw [independent_map _ fun i (τ : Table n Msg) => τ.send (history (F.input ∘ W.block) (W.simulate F t) i)]
  refine congrArg _ (funext fun i => ext_expect fun φ => ?_)
  simp only [auxiliary, expect_map, expect_bind, expect_const]
  exact expect_randomEntries _ (mem_image.2 ⟨F, mem_univ F, rfl⟩) φ

/-- The same holds for the outputs. -/
theorem decide_entries : ((independent ((W.auxiliary P hm).message t)).map
      fun x i => (x i).decide (history (F.input ∘ W.block) (W.simulate F t) i)) =
    independent fun i => P.decide i (history (F.input ∘ W.block) (W.simulate F t) i) := by
  rw [independent_map _ fun i (τ : Table n Msg) => τ.decide (history (F.input ∘ W.block) (W.simulate F t) i)]
  refine congrArg _ (funext fun i => ext_expect fun φ => ?_)
  simp only [auxiliary, expect_map, expect_bind, expect_const]
  exact expect_randomEntries _ (mem_image.2 ⟨F, mem_univ F, rfl⟩) φ

/-- The attack does at least as well in the real execution as `Q` does in the auxiliary protocol. -/
theorem value_le_value_attack (small : ∀ u, 2 * #Q < #{i | W.block i = u}) (k : ℕ) (h : t.length + k = r) :
    ((W.auxiliary P hm).game Q (· = F)).value (k + 1) t ≤ (W.attack P F Q).value k (W.simulate F t) := by
  induction k generalizing t with
  | zero =>
    -- The last round is played only in the analysis. If its output is `F`, the honest entries are not in agreement.
    obtain rfl : t.length = r := h
    show _ ≤ expect (independent fun i => P.decide i _) _
    rw [← decide_entries (hm := hm), expect_map]
    refine expect_mono fun x _ => iSup₂_le fun y hy => ?_
    by_cases forced : (W.auxiliary P hm).output (t ++ [y]) = F
    · refine (Protocol.payoff_le_one _).trans (ite_eq_left fun agreed => ?_).ge
      have defeats := (W.exists_defeating_pattern (fun k i => (W.table (t ++ [y]) k i).send)
        (fun i => (W.table (t ++ [y]) t.length i).decide) hm).choose_spec Q small
      rw [show Exists.choose _ = F from forced] at defeats
      refine defeats (agreed.congr fun i hi => ?_)
      rw [view, execution_append, ← hy.1 i fun hQ => hi (mem_union_left _ hQ)]
      simp [table]
    · exact (ite_eq_right forced).le.trans bot_le
  | succ k ih =>
    -- The corrupted players send what their tables prescribe under `F`.
    refine Game.value_succ_le _ (PMF.map_id _) (send_entries (hm := hm))
      fun x _ y hy => ⟨_, ⟨fun i hi => funext fun j => ?_, fun _ _ => trivial⟩,
        (ih (t := t ++ [y]) (by simp; omega)).trans_eq (congrArg _ (simulate_append y))⟩
    obtain ⟨hQ, hF⟩ : i ∉ Q ∧ W.block i ∉ F.faulty := by simpa [attack, corrupted] using hi
    rw [deliver, ite_eq_right fun lost => hF lost.faulty, hy.1 i hQ]
    rfl

/-- If a set `Q` smaller than half a block can force the pattern `F`, then `Q` and the faulty blocks can prevent
agreement. -/
theorem exists_attack (small : ∀ u, 2 * #Q < #{i | W.block i = u}) {p : ℝ} (hp : 0 ≤ p)
    (strong : p < (W.auxiliary P hm).power Q (· = F)) : ∃ σ : Strategy (W.corrupted F Q) (Fin n → Msg),
      p ≤ prob (P.outputs (F.input ∘ W.block) σ r) fun output => ¬Agreed (W.corrupted F Q) (F.input ∘ W.block) output := by
  have := ((ENNReal.ofReal_lt_ofReal_iff (hp.trans_lt strong)).2 strong).trans_eq Protocol.ofReal_power
  obtain ⟨σ, -, wins⟩ := Game.exists_strategy (G := W.attack P F Q) (fun _ _ => ⟨fun _ => W.silence, trivial⟩)
    (fun _ => expect_le fun _ _ => by split_ifs <;> simp) (this.trans_le (value_le_value_attack small r (zero_add r)))
  refine ⟨σ, (ENNReal.ofReal_le_ofReal_iff (prob_nonneg _ _)).1 (wins.trans ?_)⟩
  rw [ofReal_prob]
  exact (expect_bind _ _ _).ge

end Network

end CoinFlipping
