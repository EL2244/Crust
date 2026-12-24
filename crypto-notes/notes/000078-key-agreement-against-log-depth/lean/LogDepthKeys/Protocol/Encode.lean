import LogDepthKeys.Protocol.Position
import LogDepthKeys.Protocol.EncodedMessages
import LogDepthKeys.Circuits.Bridge

/-!
# Sums that nobody adds (Section 4 and Construction 8.4)

An affine conversation is held in encoded form, in which each bit has a single term. The parties end up in the same
position as before, except that the formulas for the secret have become programs, which solve a linear system to find
the plain messages.

We let the `j`th plain message of Theorem 7.8 be the whole of the first `j` messages, so that no padding is needed.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Matrix

variable {Z J : Type} [Fintype Z] [Fintype J] {D n k e size depth : ℕ} {ε : ℝ}

/-! ## An affine conversation, in the form `v ↦ A v + b` -/

namespace Conversation

variable (C : Conversation)

/-- The first `j` messages of a transcript. The later bits are blank. -/
def upTo (t : C.Bit → F2) (j : ℕ) : C.Bit → F2 := fun i => if C.turn i < j then t i else 0

theorem upTo_succ (t : C.Bit → F2) (j : ℕ) (i : C.Bit) :
    C.upTo t (j + 1) i = if C.turn i = j then t i else C.upTo t j i := by
  unfold upTo
  split_ifs <;> first | rfl | omega

/-- The sender of the message `j` prepares the matrix and the vector `x r j` from its coins, in depth `D`. -/
structure HasInputs (x : (C.Coin → F2) → ℕ → AffineInput C.Bit) (D : ℕ) : Prop where
  plain_eq : ∀ r j, plain (x r) j = C.upTo (C.transcript r) j
  matrix : ∀ j i i', (fun r => (x r j).1 i i') ∈ C.prepared (C.sender j) D
  vector : ∀ j i, (fun r => (x r j).2 i) ∈ C.prepared (C.sender j) D

variable {C} in
theorem HasInputs.plain_last {x : (C.Coin → F2) → ℕ → AffineInput C.Bit} (h : C.HasInputs x D) (r : C.Coin → F2) :
    plain (x r) C.messages = C.transcript r :=
  (h.plain_eq r _).trans (funext fun i => ite_eq_left (C.turn_lt i))

variable {C} in
/-- The matrix of a message has a row for each of its own bits, and copies all other bits. -/
theorem IsAffine.exists_inputs (h : C.IsAffine D 0) (hD : 2 * D ≤ n) : ∃ x, C.HasInputs x n := by
  classical
  choose row β hrow hβ sends using fun i => AffineIn.exists_row (I := (C.turn · < C.turn i)) (k := D) (h i)
  refine ⟨fun r j => (of fun i => if C.turn i = j then row i r else Pi.single i 1,
    fun i => if C.turn i = j then β i r else 0), fun r j => ?_, fun j i i' => ?_, fun j i => ?_⟩
  · induction j with
    | zero => rfl
    | succ j ih =>
      funext i
      rw [plain, ih, upTo_succ]
      obtain rfl | other := eq_or_ne (C.turn i) j
      · have : C.transcript r i = row i r ⬝ᵥ C.upTo (C.transcript r) (C.turn i) + β i r := sends i r
        simp [mulVec, this]
      · simp [mulVec, other]
  · obtain rfl | other := eq_or_ne (C.turn i) j
    · exact ((hrow i i').mono (by omega)).congr (by simp)
    · exact (HasDepth.const ((Pi.single i 1 : C.Bit → F2) i')).congr (by simp [other])
  · obtain rfl | other := eq_or_ne (C.turn i) j
    · exact ((hβ i).mono (by omega)).congr (by simp)
    · exact (HasDepth.const 0).congr (by simp [other])

open Classical in
/-- The inputs of the simulator, with which each sender simply announces its part of the transcript `t`. -/
def announce (t : C.Bit → F2) (j : ℕ) : AffineInput C.Bit := (1, fun i => if C.turn i = j then t i else 0)

theorem plain_announce (t : C.Bit → F2) (j : ℕ) : plain (C.announce t) j = C.upTo t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    simp only [plain, ih, announce, one_mulVec, Pi.add_apply, upTo_succ]
    split_ifs with h <;> simp [upTo, h]

variable {C} in
/-- If only the first message of a template depends on `z`, then only the first input of the simulator does. -/
theorem Template.announce_fill (T : C.Template Z 0) (z : Z → F2) :
    C.announce (T.fill z) = addToFirst (∑ k, z k • (T.row · k)) (C.announce T.constant) := by
  funext j
  rw [addToFirst]
  split_ifs with first
  · refine Prod.ext (zero_add _).symm (funext fun i => ?_)
    obtain h | h := (C.turn i).eq_zero_or_pos
    · simp [announce, fill, dotProduct, Finset.sum_apply, first, h, mul_comm]
    · simp [announce, Finset.sum_apply, first, h.ne', T.row_eq_zero i h]
  · refine Prod.ext rfl (funext fun i => ite_congr rfl (fun h => ?_) fun _ => rfl)
    rw [fill, T.row_eq_zero i (by omega), zero_dotProduct, zero_add]

end Conversation

/-! ## The encoded conversation -/

namespace Position

/-- The position after the same conversation in encoded form. Each sender has fresh coins for each message. -/
abbrev encode (P : Position J) (E : AffineEncoding P.Bit P.messages) (x : (P.Coin → F2) → ℕ → AffineInput P.Bit) :
    Position J where
  Coin := P.Coin ⊕ Fin P.messages × Fin E.coins
  Bit := Fin P.messages × Fin E.length
  owner := Sum.elim P.owner fun c => P.sender c.1
  messages := P.messages
  sender := P.sender
  turn b := b.1
  turn_lt b := b.1.2
  transcript r := E.send (x (r ∘ Sum.inl)) fun j c => r (.inr (j, c))
  knower := P.knower
  secret r := P.secret (r ∘ Sum.inl)
  copy r := P.copy (r ∘ Sum.inl)

variable {P : Position J} {E : AffineEncoding P.Bit P.messages} {x : (P.Coin → F2) → ℕ → AffineInput P.Bit}
  {ψ : J → (Z → F2) → F2}

section
omit [Fintype J]

theorem mem_coinsOf_encode {p : Party} :
    ∀ w ∈ P.coinsOf p, (fun r => w (r ∘ Sum.inl)) ∈ (P.encode E x).coinsOf p := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨.inl c, hc, rfl⟩

/-- Each bit now has a single term, whose coefficients are prepared in logarithmic depth. -/
theorem isAffine_encode (hx : P.HasInputs x n) (bits : Fintype.card P.Bit ≤ 2 ^ n) (coins : E.coins ≤ 2 ^ n) :
    (P.encode E x).IsAffine (n + (2 * n + 2)) P.messages := by
  intro b
  -- A coefficient is a linear form in the entries of the sender's input and in its fresh coins.
  have coefficient (L : AffineInput P.Bit × Str E.coins →ₗ[F2] F2) :
      HasDepth ((P.encode E x).coinsOf (P.sender b.1)) (n + (2 * n + 2))
        fun r => L (x (r ∘ Sum.inl) b.1, fun c => r (.inr (b.1, c))) := by
    refine HasDepth.linear (L ∘ₗ AffineEncoding.unpack _)
      (a := fun r i => inputBits (x (r ∘ Sum.inl)) (fun j c => r (Sum.inr (j, c))) (b.1, i)) ?_ ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact Size.add (Size.mul bits bits le_rfl) (Size.add (c := n + 1) bits coins (by omega)) (by omega)
    · rintro (⟨i, i'⟩ | i | c)
      exacts [hx.matrix _ _ _ |>.comap _ mem_coinsOf_encode, hx.vector _ _ |>.comap _ mem_coinsOf_encode,
        .input ⟨.inr (b.1, c), rfl, rfl⟩]
  obtain ⟨α, β, b', earlier | rfl, label⟩ := E.is_label b
  · exact ⟨Unit, inferInstance, _, _, _, Nat.one_le_two_pow, fun _ => coefficient α, coefficient β,
      fun _ => ⟨b', earlier, rfl⟩, fun r => by simp [label]⟩
  · exact .of_hasDepth ((coefficient β).congr fun r => by simp [label])

/-- **Step 1 of the reduction: passing to the plain protocol.** The encoded messages can be simulated from the plain
ones. -/
theorem outcome_encode (hx : P.HasInputs x D) :
    (P.encode E x).outcome = P.outcome.bind fun (t, strings) => (law (E.send (P.announce t))).map (·, strings) := by
  rw [outcome, law_sumElim, outcome, law_bind]
  refine Law.bind_congr _ fun r => ?_
  have hidden := E.hides (x r) (P.announce (P.transcript r)) fun j _ => by rw [hx.plain_eq, P.plain_announce]
  exact congrArg (Law.map · (·, P.secret r, P.copy r)) ((law_equiv (Equiv.curry _ _ _) _).trans hidden)

/-- Since only the first plain message depends on `z`, the simulation is affine in `z`. -/
theorem randomAffine_simulation (T : P.Template Z 0) :
    (P.encode E x).RandomAffine P.messages fun z => law (E.send (P.announce (T.fill z))) := by
  refine .mixture (unif (Fin P.messages → Str E.coins)) fun r => ?_
  choose L hL using E.affine_in_first (P.announce T.constant) r
  refine .of_template ⟨fun b k => L b (T.row · k), E.send (P.announce T.constant) r, fun b h => absurd b.1.2 h.not_gt⟩
    fun z => funext fun b => ?_
  rw [T.announce_fill, hL]
  simp [Conversation.Template.fill, dotProduct, mul_comm]

/-- Eve first computes the sums. -/
theorem Breakable.encode (h : P.Breakable n e ε) (hx : P.HasInputs x D) (hE : E.Decodable size depth) :
    (P.encode E x).Breakable (Fintype.card P.Bit * size + n) (depth + e) ε := by
  obtain ⟨guess, circuit, right⟩ := h
  refine ⟨fun r => guess (r ∘ Sum.inl),
    (circuit.comap_bits fun r : (P.encode E x).Coin → F2 => r ∘ Sum.inl).comp (.range fun i => ?_),
    (pr_old_coins fun r => guess r ≠ P.secret r).trans_le right⟩
  obtain ⟨decode, small, decodes⟩ := hE _ le_rfl i
  have := small.circ.comap (P.encode E x).transcript
  simp only [Set.image_singleton, decodes, hx.plain_last, Nat.floor_natCast] at this
  exact this.mono_inputs (Set.image_subset_iff.2 (Set.range_subset_iff.2 fun b => ⟨b, rfl⟩))

/-- A formula in the plain messages is a program in the encoded ones. -/
theorem hasProgram_encode {f : (P.Coin → F2) → F2} (h : HasDepth (P.available k) e f) (hx : P.HasInputs x D)
    (programs : ∀ i, HasProgram (bitsOf (Function.uncurry E.send)) (2 ^ n) fun s => plain s.1 P.messages i) :
    HasProgram ((P.encode E x).available k) (2 ^ e * 2 ^ n) fun r => f (r ∘ Sum.inl) := by
  refine h.hasProgram.subst _ ?_
  rintro w (own | ⟨i, -, rfl⟩)
  · exact (HasProgram.input (.inl (HasDepth.comap own _ mem_coinsOf_encode))).mono Nat.one_le_two_pow
  · exact ((programs i).comap (fun r : (P.encode E x).Coin → F2 => (x (r ∘ Sum.inl), fun j c => r (.inr (j, c))))
      (Set.forall_mem_range.2 fun b => .inr ⟨b, b.1.2, rfl⟩)).congr fun r => by rw [hx.plain_last]

end

theorem SamplesBackwards.encode (h : P.SamplesBackwards ψ 0 ε) (hx : P.HasInputs x D) :
    (P.encode E x).SamplesBackwards ψ P.messages ε := by
  obtain ⟨history, close, affine⟩ := h
  refine ⟨fun a => (history a).bind fun t => law (E.send (P.announce t)), ?_,
    fun pairs => (affine pairs).bind _ randomAffine_simulation⟩
  rw [outcome_encode hx]
  exact close.bind_left _

/-- Encoding keeps the invariant, and now all messages are encoded. -/
theorem Invariant.encode (h : P.Invariant ψ n 0 ε) (hx : P.HasInputs x n) (bits : Fintype.card P.Bit ≤ 2 ^ n)
    (length : E.length ≤ 2 ^ n) (coins : E.coins ≤ 2 ^ n) (hE : E.Decodable (2 ^ n) (P.messages * n : ℕ)) :
    (P.encode E x).Invariant ψ (n + (2 * n + 2)) P.messages ε where
  known j := mem_coinsOf_encode _ (h.known j)
  small :=
    calc (P.encode E x).size
      _ = Fintype.card P.Coin + P.messages * E.coins + P.messages * E.length := by simp [Conversation.size]
      _ ≤ P.messages * 2 ^ n + P.messages * 2 ^ n + P.messages * 2 ^ n := by
        have : Fintype.card P.Coin ≤ P.messages * 2 ^ n := (Nat.le_add_right _ _).trans h.small
        gcongr
      _ = P.messages * (3 * 2 ^ n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Size.mul (a := 2) (by decide) le_rfl (by omega))
  affine := isAffine_encode hx bits coins
  backwards := h.backwards.encode hx
  attack := by
    refine (h.attack.encode hx hE).mono ?_ ((mul_add ..).ge.trans (Nat.mul_le_mul_left _ (by omega))) le_rfl
    calc Fintype.card P.Bit * 2 ^ n + P.messages * 2 ^ n
      _ ≤ P.messages * 2 ^ n * 2 ^ n + P.messages * 2 ^ n := by
        have : Fintype.card P.Bit ≤ P.messages * 2 ^ n := (Nat.le_add_left _ _).trans h.small
        gcongr
      _ = P.messages * (2 ^ (2 * n) + 2 ^ n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Size.add le_rfl le_rfl (by omega))

end Position

end LogDepthKeys
