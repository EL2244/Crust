import LogDepthKeys.Protocol.Transfer
import LogDepthKeys.Protocol.Encode
import LogDepthKeys.Affine.Messages

/-!
# The protocol (Section 8.2)

The parties make the puzzle together, one stage for each link of the chain (`exists_plain`). They hold that conversation
in encoded form (`exists_encoded`). Then they run one more stage, with ordinary messages, whose votes carry the key
(`exists_last_stage`).

Throughout, the decoders have depth at most `k`, and the lists and the number `τ` of votes are at most `2 ^ k`. Then a
majority of votes has depth at most `15 k`, and `300 k` is a generous bound on all other depths and exponents in one
stage. What matters is that neither grows with the number of stages.
-/

noncomputable section

namespace LogDepthKeys.Position

open Complexity

variable {Z J J' : Type} [Fintype Z] [Fintype J] [Fintype J'] {τ r D m k : ℕ} {ε : ℝ}
  {ψ : J → (Z → F2) → F2} {ψ' : J' → (Z → F2) → F2}

/-- **One stage.** The knower applies the next decoder. The other party lays out its programs for the outputs as
matrices, plays guess or ask, and sends the next string by votes. -/
theorem Invariant.exists_stage {P : Position J} (h : P.Invariant ψ (300 * k) m ε) (hm : m ≤ P.messages)
    (programs : ∀ j, HasProgram (P.available k) (2 ^ (15 * k)) (P.copy · j)) {d : (J → F2) → J' × Fin τ → F2}
    (link : IsLink (fun p => ψ' p.1) ψ d) (shallow : ∀ p, HasDepth (coords J) k (d · p)) (hk : 1 ≤ k) (hτ : τ ≤ 2 ^ k)
    (hJ : Fintype.card J' ≤ 2 ^ k) :
    ∃ P' : Position J', P'.knower = P.knower.other ∧ P'.messages = P.messages + 3 ∧
      P'.Invariant ψ' (300 * k) m (Fintype.card J' * Votes.failure τ + ε) ∧
      ∀ j, HasDepth (P'.available k) (15 * k) (P'.copy · j) := by
  -- The knower has evaluated its link at the start. The other party only writes down a matrix for each output.
  have secret (p) : HasDepth (P.coinsOf P.knower) k ((P.decode d).secret · p) :=
    (shallow p).comap P.secret (Set.forall_mem_range.2 h.known)
  choose H entries values using fun p =>
    ((shallow p).hasProgram.subst P.copy (Set.forall_mem_range.2 programs)).exists_matrix
  refine ⟨(P.decode d).transfer fun r p => H p r, rfl, rfl, ?_,
    fun j => (hasDepth_copy_transfer hτ secret j).mono (by omega)⟩
  have more : k ≤ 17 * k := by omega
  have hN : 2 ^ k * 2 ^ (15 * k) + 1 ≤ 2 ^ (17 * k) :=
    Size.add (b := 0) (Size.mul le_rfl le_rfl le_rfl) le_rfl (by omega)
  exact {
    known j := ⟨.inr (.inl j), rfl, rfl⟩
    small := by
      have : 2 ^ (4 * (17 * k) + 4) ≤ 2 ^ (300 * k) := Size.mono le_rfl (by omega)
      have := h.small
      exact (size_transfer_le hN (Size.mono hτ more) (Size.mono hJ more)).trans (by simp only [add_mul]; omega)
    affine := isAffine_transfer h.affine hm hN (Size.mono hτ more) (by omega) (fun p => (secret p).mono more)
      fun p i j => available_mono more (mem_available (entries p i j))
    backwards := (h.backwards.decode link).transfer fun r p => values p r
    attack := by
      have decoders : Fintype.card (J' × Fin τ) * 2 ^ k ≤ 2 ^ (300 * k) := by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact Size.mul (Size.mul hJ hτ le_rfl) le_rfl (by omega)
      have majorities : Fintype.card J' * 2 ^ (1 + (10 * k + 4)) ≤ 2 ^ (300 * k) := Size.mul hJ le_rfl (by omega)
      refine ((h.attack.decode shallow).transfer hτ).mono ?_ ?_ le_rfl <;> simp only [add_mul] <;> omega }

/-- **The plain protocol** (Construction 8.3) has one stage for each link. The parties take alternate links, and either
may be made to end up with the last output. -/
theorem exists_plain (chain : HasChain τ k k r ψ) (hk : 1 ≤ k) (hτ : τ ≤ 2 ^ k) (p : Party) :
    ∃ P : Position J, P.knower = p ∧ P.messages = 3 * r + 1 ∧
      P.Invariant ψ (300 * k) 0 (r * (2 ^ k * Votes.failure τ)) ∧
      ∀ j, HasDepth (P.available k) (15 * k) (P.copy · j) := by
  induction chain generalizing p with
  | @linear J _ _ few linear =>
    exact ⟨start J p, rfl, rfl, (invariant_start p linear few).mono (by omega) (by simp),
      fun j => .input (.inr ⟨j, Nat.one_pos, rfl⟩)⟩
  | @link r J _ _ _ _ _ _ few link shallow _ ih =>
    obtain ⟨P, knower, messages, invariant, formulas⟩ := ih p.other
    obtain ⟨P', knower', messages', invariant', formulas'⟩ :=
      invariant.exists_stage (Nat.zero_le _) (fun j => (formulas j).hasProgram) link shallow hk hτ few
    refine ⟨P', by simp [knower', knower], by omega, invariant'.mono le_rfl ?_, formulas'⟩
    have : (Fintype.card J : ℝ) ≤ 2 ^ k := mod_cast few
    push_cast
    linarith [mul_le_mul_of_nonneg_right this (Votes.failure_nonneg τ)]

/-- **The encoded conversation.** If the messages are few, Theorem 7.8 encodes them all at polynomial cost. -/
theorem exists_encoded : ∃ C ≥ 1, ∀ {Z J : Type} [Fintype Z] [Fintype J] {P : Position J} {ψ : J → (Z → F2) → F2}
    {D k : ℕ} {ε : ℝ}, P.Invariant ψ D 0 ε → (∀ j, HasDepth (P.available k) D (P.copy · j)) → (P.messages + 2) ^ C ≤ D →
    ∃ P' : Position J, P'.knower = P.knower ∧ P'.messages = P.messages ∧ P'.Invariant ψ (C * D) P'.messages ε ∧
      ∀ j, HasProgram (P'.available k) (2 ^ (C * D)) (P'.copy · j) := by
  obtain ⟨A, encoding⟩ := exists_affineEncoding
  obtain ⟨B, solving⟩ := AffineEncoding.hasProgram_plain
  have large : 2 * (A + 1) ≤ (2 * B + 4) * (2 * (A + 1)) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨(2 * B + 4) * (2 * (A + 1)), by omega, @fun Z J _ _ P ψ D k ε h formulas few => ?_⟩
  -- Theorem 7.8 applies, since the plain messages have at most `2 ^ (2 D)` bits.
  have hM : P.messages + 2 ≤ D := (Nat.le_self_pow (by omega) _).trans few
  have bits : Fintype.card P.Bit ≤ 2 ^ (2 * D) :=
    (Nat.le_add_left _ _).trans (h.small.trans (Size.mul (Size.of_le (a := D) (by omega)) le_rfl (by omega)))
  obtain ⟨E, length, coins, decodable⟩ := encoding P.messages (2 * D) P.Bit
    (((Nat.pow_le_pow_right (by omega) (by omega)).trans few).trans (by omega)) bits
  -- All sizes are now at most `2 ^ n`.
  obtain ⟨n, hn⟩ : ∃ n, n = A * (2 * D) + 2 * D := ⟨_, rfl⟩
  rw [show (2 * B + 4) * (2 * (A + 1)) * D = B * (2 * n) + 4 * n by rw [hn]; ring]
  replace bits : Fintype.card P.Bit ≤ 2 ^ n := Size.mono bits (by omega)
  replace length : E.length ≤ 2 ^ n := Size.mono length (by omega)
  replace coins : E.coins ≤ 2 ^ n := Size.mono coins (by omega)
  have shallow : A * P.messages * (2 * D) ≤ P.messages * n :=
    Nat.le.intro (k := P.messages * (2 * D)) (by rw [hn]; ring)
  replace decodable : E.Decodable (2 ^ n) (P.messages * n : ℕ) := fun j hj i =>
    (decodable j hj i).imp fun _ h => ⟨h.1.mono (Size.mono le_rfl (by omega)) (Nat.cast_le.2 shallow), h.2⟩
  -- The senders prepare their matrices, and the plain messages have programs in the encoded ones.
  obtain ⟨x, hx⟩ := h.affine.exists_inputs (n := n) (by omega)
  have programs := solving _ _ (2 * n) _ _ E decodable (by omega) (Size.mono length (by omega))
    (Size.add bits coins (by omega))
  have invariant := (h.mono (by omega) le_rfl).encode hx bits length coins decodable
  exact ⟨P.encode E x, rfl, rfl, invariant.mono (by omega) le_rfl,
    fun j => (hasProgram_encode (formulas j) hx programs).mono (Size.mul le_rfl le_rfl (by omega))⟩

/-- **The last stage** (Section 4.3). The chain ends in `τ` bits that one party knows and the other has programs for.
That is how every stage begins. So one more stage, with no decoder, sends a single bit. -/
theorem Invariant.exists_last_stage {P : Position (Unit × Fin τ)} {f : (Z → F2) → F2}
    (h : P.Invariant (fun _ => f) D P.messages ε) (programs : ∀ j, HasProgram (P.available D) (2 ^ D) (P.copy · j))
    (hD : 1 ≤ D) (hτ : τ ≤ 2 ^ D) :
    ∃ P' : Position Unit, P'.knower = P.knower.other ∧ P'.messages = P.messages + 3 ∧
      P'.Invariant (fun _ => f) (300 * D) P.messages (Votes.failure τ + ε) ∧
      HasDepth (P'.available (300 * D)) (300 * D) (P'.copy · ()) := by
  have identity : IsLink (fun _ : Unit × Fin τ => f) (fun _ => f) fun a => a :=
    ⟨Law.pure, rfl, fun pairs => ⟨.pure pairs, fun _ => rfl⟩⟩
  obtain ⟨P', knower, messages, invariant, formula⟩ :=
    (h.mono (D' := 300 * D) (by omega) le_rfl).exists_stage (ψ' := fun _ : Unit => f) le_rfl
      (fun j => (programs j).mono (Size.mono le_rfl (by omega))) identity .coord hD hτ Nat.one_le_two_pow
  exact ⟨P', knower, messages, invariant.mono le_rfl (by simp),
    ((formula ()).of_subset (available_mono (by omega))).mono (by omega)⟩

/-- **The whole conversation** (Construction 8.4). At its end Alice knows one bit, Bob has a shallow formula for it, and
all but the last three messages are encoded. -/
theorem exists_final : ∃ C ≥ 1, ∀ {Z : Type} [Fintype Z] {f : (Z → F2) → F2} {τ r k : ℕ},
    (HasChain τ k k r fun _ : Unit × Fin τ => f) → τ ≤ 2 ^ k → (3 * r + 3) ^ C ≤ k →
    ∃ P : Position Unit, P.knower = .alice ∧ P.messages = 3 * r + 4 ∧
      P.Invariant (fun _ => f) (C * k) (3 * r + 1) ((r + 1) * (2 ^ k * Votes.failure τ)) ∧
      HasDepth (P.available (C * k)) (C * k) (P.copy · ()) := by
  obtain ⟨C, hC, encoded⟩ := exists_encoded
  refine ⟨300 * (C * 300), by omega, @fun Z _ f τ r k chain hτ few => ?_⟩
  have hk : 1 ≤ k := (Nat.one_le_pow _ _ (by omega)).trans few
  have more : k ≤ C * (300 * k) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hC)
  replace few : (3 * r + 1 + 2) ^ C ≤ 300 * k :=
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans few).trans (by omega)
  -- The parties make the puzzle together,
  obtain ⟨P₁, knower₁, messages₁, invariant₁, formulas₁⟩ := exists_plain chain hk hτ .bob
  -- in encoded form,
  obtain ⟨P₂, knower₂, messages₂, invariant₂, programs₂⟩ :=
    encoded invariant₁ (fun j => (formulas₁ j).mono (by omega)) (messages₁ ▸ few)
  -- and then Alice sends the key.
  obtain ⟨P₃, knower₃, messages₃, invariant₃, formula₃⟩ :=
    invariant₂.exists_last_stage (fun j => (programs₂ j).of_subset (available_mono more)) (by omega) (Size.mono hτ more)
  rw [messages₂, messages₁] at messages₃ invariant₃
  rw [knower₂, knower₁] at knower₃
  rw [mul_assoc, mul_assoc]
  refine ⟨P₃, knower₃, messages₃, invariant₃.mono le_rfl ?_, formula₃⟩
  linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := k) (one_le_two (α := ℝ))) (Votes.failure_nonneg τ)]

end LogDepthKeys.Position
