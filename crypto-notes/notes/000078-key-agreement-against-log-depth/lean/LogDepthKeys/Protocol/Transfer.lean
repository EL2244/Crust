import LogDepthKeys.Protocol.Position
import LogDepthKeys.Protocol.Votes

/-!
# Taking turns (Sections 3.3 and 8.2)

In a position, `𝒫` knows the bits `a` and `𝒬` has programs for them. Three more messages, the keys, the replies and the
votes, leave the parties with their roles exchanged: `𝒬` knows a new string `κ`, and `𝒫` has a formula for it. That
formula reads only the votes and `a`, so the formulas do not grow from one stage to the next.

As in Part I of the paper, the next string is itself sent by votes. Part II sends a one-time pad for it instead.
-/

noncomputable section

namespace LogDepthKeys.Position

open Complexity Exchange

variable {Z J T : Type} [Fintype Z] [Fintype J] {N τ D m n k e : ℕ} {ε : ℝ}

/-- The transcript `t`, followed by the messages of the exchanges. -/
def append (t : T → F2) (m : J × Fin τ → Messages N) : T ⊕ (J × Fin τ) × Exchange.Bit N → F2 :=
  Sum.elim t fun b => (m b.1).bit b.2

/-- The position after a transfer, in which `H` gives the matrices of the programs of `𝒬`. The old coins and bits are on
the left. Of the new coins, only those that encrypt belong to `𝒫`. -/
abbrev transfer (P : Position (J × Fin τ)) (H : (P.Coin → F2) → J × Fin τ → Key N) : Position J where
  Coin := P.Coin ⊕ Votes.Coin J N τ
  Bit := P.Bit ⊕ (J × Fin τ) × Exchange.Bit N
  owner
    | .inl c => P.owner c
    | .inr (.inr (_, .inr _)) => P.knower
    | .inr _ => P.knower.other
  messages := P.messages + 3
  sender j := if j < P.messages then P.sender j else if j = P.messages + 1 then P.knower else P.knower.other
  turn := Sum.elim P.turn fun b => P.messages + b.2.turn
  turn_lt := by
    rintro (i | ⟨_, b⟩)
    exacts [Nat.lt_add_right 3 (P.turn_lt i), by cases b <;> simp]
  transcript r :=
    append (P.transcript (r ∘ Sum.inl)) (Votes.play (H (r ∘ Sum.inl)) (P.secret (r ∘ Sum.inl)) (r ∘ Sum.inr))
  knower := P.knower.other
  secret r j := r (.inr (.inl j))
  copy r := Votes.tally (P.secret (r ∘ Sum.inl)) (Votes.play (H (r ∘ Sum.inl)) (P.secret (r ∘ Sum.inl)) (r ∘ Sum.inr))

variable {P : Position (J × Fin τ)} {H : (P.Coin → F2) → J × Fin τ → Key N}

/-! ## (a) What the parties compute -/

theorem mem_coinsOf_transfer {p : Party} :
    ∀ w ∈ P.coinsOf p, (fun r => w (r ∘ Sum.inl)) ∈ (P.transfer H).coinsOf p := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨.inl c, hc, rfl⟩

theorem mem_heard_transfer {j : ℕ} : ∀ w ∈ P.heard j, (fun r => w (r ∘ Sum.inl)) ∈ (P.transfer H).heard j := by
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨.inl i, hi, rfl⟩

/-- The three new messages are affine, with coefficients whose depth does not depend on the earlier stages. -/
theorem isAffine_transfer (h : P.IsAffine D m) (hm : m ≤ P.messages) (hN : N + 1 ≤ 2 ^ k) (hτ : τ ≤ 2 ^ k)
    (hD : 12 * k + 7 ≤ D) (secret : ∀ p, (P.secret · p) ∈ P.prepared P.knower k)
    (entries : ∀ p i j, (H · p i j) ∈ P.available k) : (P.transfer H).IsAffine D m := by
  rintro (i | ⟨p, b⟩)
  · simp only [Sum.elim_inl, P.turn_lt i, ite_true]
    exact (h i).comap _ mem_coinsOf_transfer mem_heard_transfer
  have late : ¬P.messages + b.turn < m ∧ ¬P.messages + b.turn < P.messages := by omega
  simp only [Sum.elim_inr, late, add_right_inj, ite_false, apply_ite (Conversation.coinsOf _)]
  refine .mono (D := 12 * k + 7) (k := 2 * k) ?_ hD (by omega)
  exact affineIn_bit hN hτ (b := b) (H := fun r => H (r ∘ Sum.inl) p) (r := fun r c => r (Sum.inr (Sum.inr (p, c))))
    (asker := (P.transfer H).coinsOf P.knower.other) (knower := (P.transfer H).coinsOf P.knower)
    (heard := fun t => (P.transfer H).heard (P.messages + t))
    (askerCoins := fun c => ⟨.inr (.inr (p, .inl c)), rfl, rfl⟩)
    (hκ := ⟨.inr (.inl p.1), rfl, rfl⟩)
    (hH := fun i j => (entries p i j).imp (HasDepth.comap · _ mem_coinsOf_transfer) (mem_heard_transfer _))
    (knowerCoins := fun c => ⟨.inr (.inr (p, .inr c)), rfl, rfl⟩)
    (ha := HasDepth.comap (secret p) _ mem_coinsOf_transfer)
    (sent := fun b => ⟨.inr (p, b), Nat.lt_succ_self _, rfl⟩)

/-- The new formula is a majority of votes plus bits that its owner has had all along. -/
theorem hasDepth_copy_transfer (hτ : τ ≤ 2 ^ k) (secret : ∀ p, (P.secret · p) ∈ P.prepared P.knower k) (j : J) :
    HasDepth ((P.transfer H).available k) (1 + (10 * k + 4)) ((P.transfer H).copy · j) := by
  refine .majority (by simpa using hτ) fun l =>
    .add (.input (.inr ⟨.inr ((j, l), .vote), Nat.lt_succ_self _, rfl⟩)) (.input (.inl ?_))
  rw [Party.other_other]
  exact HasDepth.comap (secret _) _ mem_coinsOf_transfer

theorem size_transfer_le (hN : N + 1 ≤ 2 ^ k) (hτ : τ ≤ 2 ^ k) (hJ : Fintype.card J ≤ 2 ^ k) :
    (P.transfer H).size ≤ P.size + 2 ^ (4 * k + 4) := by
  have exchanges := Size.mul (Size.mul hJ hτ le_rfl) (card_coin_add_card_bit_le hN hτ) le_rfl
  refine le_trans (le_of_eq ?_) (Nat.add_le_add_left (Size.add hJ exchanges (by omega)) P.size)
  simp only [Conversation.size, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ## (b) The reduction, with the steps numbered as in Section 8.3 -/

/-- The outcome of a transfer after the transcript `t`, if the moves are uniform and no majority is wrong. -/
def continuation (t : T → F2) (a : J × Fin τ → F2) (H : J × Fin τ → Key N) :
    Law ((T ⊕ (J × Fin τ) × Exchange.Bit N → F2) × (J → F2) × (J → F2)) :=
  (unif (J → F2)).bind fun κ => (Votes.exchanges H κ a).map fun m => (append t m, κ, κ)

theorem close_transfer : Close (Fintype.card J * Votes.failure τ) (P.transfer H).outcome
    ((unif (P.Coin → F2)).bind fun r => continuation (P.transcript r) (P.secret r) (H r)) := by
  rw [outcome, law_sumElim]
  exact .bind _ fun r => (Votes.close_play (H r) (P.secret r)).map fun s => (append (P.transcript r) s.1, s.2)

/-- **Step 2 of the reduction: passing to ideal exchanges.** Only the values of the programs matter, so the new outcome
depends on the old coins only through the old outcome. -/
theorem close_transfer_constant (values : ∀ r p, (H r p).HasValue (P.copy r p)) :
    Close (Fintype.card J * Votes.failure τ) (P.transfer H).outcome
      (P.outcome.bind fun (t, a, a') => continuation t a fun p => constant N (a' p)) := by
  simpa only [outcome, law_bind, continuation, Votes.exchanges, basic_eq_constant (values _ _)]
    using close_transfer (H := H)

variable (N) in
/-- The transcript, drawn backwards from the new secret `κ`. The exchanges come first. Together with `κ` they determine
the old secret, from which the earlier messages are drawn. -/
def extendHistory (history : (J × Fin τ → F2) → Law (T → F2)) (κ : J → F2) :
    Law (T ⊕ (J × Fin τ) × Exchange.Bit N → F2) :=
  (Votes.backwards J N τ).bind fun (m, pairs) => (history (labels (fun p κ => κ p.1) pairs κ)).map (append · m)

/-- **Step 3: sampling in reverse order.** This is Lemma 8.2. -/
theorem ideal_extendHistory (history : (J × Fin τ → F2) → Law (T → F2)) : ideal (extendHistory N history) =
    (ideal history).bind fun (t, a, a') => continuation t a fun p => constant N (a' p) :=
  calc ideal (extendHistory N history)
    _ = (unif (J → F2)).bind fun κ => (unif (J × Fin τ → F2)).bind fun a =>
          (Votes.exchanges (fun p => constant N (a p)) κ a).bind fun m => (history a).map fun t => (append t m, κ, κ) :=
      Law.bind_congr _ fun κ => congrArg (Law.bind · fun s : _ × _ => (history s.2).map fun t => (append t s.1, κ, κ))
        (Votes.ideal_eq_backwards (N := N) (τ := τ) κ).symm
    _ = (unif (J × Fin τ → F2)).bind fun a => (history a).bind fun t => continuation t a fun p => constant N (a p) := by
      rw [Law.bind_comm]
      refine Law.bind_congr _ fun a => ?_
      simp only [continuation, Law.map]
      rw [Law.bind_comm (history a)]
      exact Law.bind_congr _ fun κ => Law.bind_comm _ _ _

/-- A label of a label is a label. -/
theorem exists_labels_labels {Y ι κ : Type} (ψ : ι → Y → F2) (inner : ι → F2 × F2) (π : κ → ι) (outer : κ → F2 × F2) :
    ∃ pairs, ∀ y, labels (fun p a => a (π p)) outer (labels ψ inner y) = labels (fun p => ψ (π p)) pairs y :=
  ⟨fun p => ((outer p).1 * (inner (π p)).1, (outer p).1 * (inner (π p)).2 + (outer p).2), fun y => funext fun p => by
    simp only [labels]
    ring⟩

/-- **Step 4: embedding the input.** If `κ` is described by labels, then so is the old secret. The messages of the
exchanges do not depend on `z` at all. -/
theorem randomAffine_extendHistory {ψ : J → (Z → F2) → F2} {history : (J × Fin τ → F2) → Law (P.Bit → F2)}
    (affine : ∀ pairs, P.RandomAffine m fun z => history (labels (fun p => ψ p.1) pairs z)) (pairs : J → F2 × F2) :
    (P.transfer H).RandomAffine m fun z => extendHistory N history (labels ψ pairs z) := by
  refine .mixture (Votes.backwards J N τ) fun (sent, outer) => ?_
  obtain ⟨oldPairs, describe⟩ := exists_labels_labels ψ pairs Prod.fst outer
  simp only [describe]
  refine (affine oldPairs).bind _ fun T => .of_template
    ⟨Sum.elim T.row 0, append T.constant sent, Sum.rec T.row_eq_zero fun _ _ => rfl⟩ fun z => funext ?_
  rintro (i | b) <;> simp [Conversation.Template.fill, append]

/-- **One stage of the reduction.** -/
theorem SamplesBackwards.transfer {ψ : J → (Z → F2) → F2} (h : P.SamplesBackwards (fun p => ψ p.1) m ε)
    (values : ∀ r p, (H r p).HasValue (P.copy r p)) :
    (P.transfer H).SamplesBackwards ψ m (Fintype.card J * Votes.failure τ + ε) := by
  obtain ⟨history, close, affine⟩ := h
  refine ⟨extendHistory N history, ?_, randomAffine_extendHistory affine⟩
  rw [ideal_extendHistory]
  exact (close_transfer_constant values).trans (close.bind_left _)

/-! ## (c) The attack -/

/-- Eve adds her guess at the bits of `𝒫` to the votes, and takes the majorities. -/
theorem Breakable.transfer (h : P.Breakable n e ε) (hτ : τ ≤ 2 ^ k) :
    (P.transfer H).Breakable (n + Fintype.card J * 2 ^ (1 + (10 * k + 4))) (e + (1 + (10 * k + 4)))
      (Fintype.card J * Votes.failure τ + ε) := by
  obtain ⟨guess, circuit, right⟩ := h
  let sent (r : (P.transfer H).Coin → F2) := Votes.play (H (r ∘ Sum.inl)) (P.secret (r ∘ Sum.inl)) (r ∘ Sum.inr)
  refine ⟨fun r => Votes.tally (guess (r ∘ Sum.inl)) (sent r), ?_, ?_⟩
  · have earlier : Circ (bitsOf (P.transfer H).transcript) n e (bitsOf fun r => guess (r ∘ Sum.inl)) :=
      (circuit.comap_bits fun r : (P.transfer H).Coin → F2 => r ∘ Sum.inl).mono_inputs
        (Set.range_subset_iff.2 fun i => ⟨.inl i, rfl⟩)
    refine earlier.trans (.range fun j => HasDepth.circ (.majority (by simpa using hτ) fun l => ?_))
    exact .add (.input (.inl ⟨.inr ((j, l), .vote), rfl⟩)) (.input (.inr ⟨(j, l), rfl⟩))
  · -- She is wrong only if a majority is wrong, or if she was wrong before.
    have majorities : ((unif _).pr fun r => (P.transfer H).copy r ≠ (P.transfer H).secret r) ≤
        Fintype.card J * Votes.failure τ := by
      simpa [outcome, continuation] using (close_transfer (H := H)).pr_le fun s => s.2.2 ≠ s.2.1
    refine le_trans (Law.pr_le_add _ fun r wrong => ?_)
      (add_le_add majorities ((pr_old_coins fun r => guess r ≠ P.secret r).trans_le right))
    exact not_and_or.1 fun ⟨tally, before⟩ => wrong ((congrArg (Votes.tally · (sent r)) before).trans tally)

end LogDepthKeys.Position
