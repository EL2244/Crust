import CoinFlipping.Rounds.Game

/-!
# A coalition gains nothing by randomizing

Our strategies are deterministic, and the paper allows randomized ones. A protocol that withstands the first kind
withstands the second: no randomized strategy beats the value of the game, and deterministic ones come as close to it
as we like.
-/

noncomputable section

namespace CoinFlipping

variable {n r : ℕ} {Msg Out : Type} {Q : Finset (Fin n)}

/-- A strategy that draws the coalition's messages at random. -/
def RandomizedStrategy (Q : Finset (Fin n)) (Msg : Type) :=
  Transcript n Msg → ({i // i ∉ Q} → Msg) → PMF ({i // i ∈ Q} → Msg)

namespace RandomizedStrategy

/-- The transcript of a given number of rounds, when the coalition follows `τ`. -/
def run (τ : RandomizedStrategy Q Msg) (honest : Transcript n Msg → Fin n → PMF Msg) : ℕ → PMF (Transcript n Msg)
  | 0 => PMF.pure []
  | r + 1 => (τ.run honest r).bind fun t => (independent (honest t)).bind fun x =>
      (τ t fun j => x j).map fun z => t ++ [Function.updateFinset x Q z]

theorem expect_run_le_value (G : Game n Msg) (free : ∀ t i m, m ∈ G.allowed t i) (τ : RandomizedStrategy G.coalition Msg)
    (r k : ℕ) : expect (τ.run G.honest r) (G.value k) ≤ G.value (r + k) [] := by
  induction r generalizing k with
  | zero => simp [run]
  | succ r ih =>
    simp only [Nat.add_right_comm r 1, run, expect_bind, expect_map]
    refine (expect_mono fun t _ => expect_mono fun x _ => expect_le fun z _ => ?_).trans (ih (k + 1))
    exact le_iSup₂_of_le (Function.updateFinset x _ z) ⟨fun _ hi => dite_eq_right hi, fun _ _ => free ..⟩ le_rfl

/-- A bound that holds against all deterministic strategies holds against all randomized ones. -/
theorem prob_le [Nonempty Msg] (τ : RandomizedStrategy Q Msg) (P : Protocol n r Msg Out) {E : Out → Prop} {p : ℝ}
    (h : ∀ σ : Strategy Q Msg, prob (P.outcome σ) E ≤ p) : prob ((τ.run P.message r).map P.output) E ≤ p := by
  classical
  let G : Game n Msg := ⟨P.message, Q, fun _ _ => Set.univ, fun t => if E (P.output t) then 1 else 0⟩
  have p0 : 0 ≤ p := (prob_nonneg _ _).trans (h fun _ _ _ => Classical.arbitrary _)
  rw [← ENNReal.ofReal_le_ofReal_iff p0, ofReal_prob, expect_map]
  refine (expect_run_le_value G (fun _ _ _ => trivial) τ r 0).trans (le_of_forall_lt_imp_le_of_dense fun v hv => ?_)
  obtain ⟨σ, -, wins⟩ := Game.exists_strategy (G := G) (fun _ _ => Set.univ_nonempty)
    (fun _ => ite_le_one le_rfl zero_le_one) hv
  refine wins.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal (h σ)))
  rw [ofReal_prob]
  exact (expect_map _ P.output fun b => if E b then 1 else 0).ge

end RandomizedStrategy

end CoinFlipping
