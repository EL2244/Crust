import LogDepthKeys.Programs.Matrix
import LogDepthKeys.Circuits.Bridge

/-!
# Guess or ask (Sections 3.1, 3.2 and 8.1)

The party `𝒫` (Alice, in Section 3) knows a bit `a`. The party `𝒬` (Bob) has a program for it, laid out as a matrix
`H`, and no time to run it. So `𝒬` guesses 0, guesses 1, or asks, and sends a public key under which `𝒫` encrypts `a`.

| `𝒬`           | its key is | its copy is | Eve reads |
|---------------|------------|-------------|-----------|
| guesses right | invertible | `a`         | nothing   |
| guesses wrong | singular   | `a + 1`     | `a`       |
| asks          | singular   | `a`         | `a`       |

The copy is right two times out of three. The last two rows look alike, so whenever Eve reads `a`, the copy is a fair
coin to her. Then `𝒬` publishes a vote: a bit `κ` of its own, masked by its copy.

The keys and the moves are defined in `Protocol.Statement`. Nothing here assumes that the encryption is secure. All
statements are exact, and hold against an unbounded Eve who sees only this exchange.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix

/-- A uniform move is a right guess, a wrong guess or a question, with equal chances. -/
theorem Move.ex_unif_eq (a : F2) (φ : Move → ℝ) :
    (unif Move).ex φ = (φ (.guess a) + φ (.guess (a + 1)) + φ .ask) / 3 := by
  have all : (Finset.univ : Finset Move) = {.guess a, .guess (a + 1), .ask} := by decide +revert
  rw [ex_unif, show Fintype.card Move = 3 by decide, all]
  simp [add_assoc]

namespace Exchange

variable {N : ℕ} {H H' U : Key N} {a b : F2}

/-! ## Encryption, after Degwekar, Vaikuntanathan and Vasudevan -/

theorem IsSecretKey.decrypts {k : Str (N + 1)} (hk : IsSecretKey U k) (h : Str (N + 1)) (a : F2) :
    encrypt U h a ⬝ᵥ k = a := by
  rw [encrypt, add_dotProduct, ← dotProduct_mulVec, hk.1, dotProduct_zero, single_dotProduct, hk.2, zero_add, mul_one]

/-- A key made from `M₀` is a real one, whose maker knows a secret key. -/
theorem isSecretKey_real (r : KeyCoins N) : IsSecretKey (publicKey (Key.M₀ N) r) (Key.secret r.2) :=
  ⟨Key.mulVec_secret r.1 r.2, Key.secret_last r.2⟩

theorem isUnit_publicKey (h : H.HasValue 1) (r : KeyCoins N) : IsUnit (publicKey H r) := by
  rw [isUnit_iff_det_ne_zero, publicKey, Key.det_randomize, h.det]
  exact one_ne_zero

/-- The matrix of a program that always has the value `b`. -/
def constant (N : ℕ) (b : F2) : Key N := Key.M₀ N + Key.corner N b

theorem hasValue_constant (b : F2) : (constant N b).HasValue b := by
  simpa only [zero_add, constant] using Key.hasValue_M₀.add_corner b

/-- A real key with an encryption of `a`. -/
def readable (N : ℕ) (a : F2) : Law (View N) := law (encryption (Key.M₀ N) a)

/-- An invertible key with an independent uniform vector, which encrypts nothing. -/
def lossy (N : ℕ) : Law (View N) := (law (publicKey (constant N 1))).prod (unif (Str (N + 1)))

theorem law_encryption_eq (h : H.HasValue b) (h' : H'.HasValue b) (a : F2) :
    law (encryption H a) = law (encryption H' a) := by
  rw [law_prod, law_prod (encryption H' a)]
  exact congrArg (Law.bind · fun U => law fun h => (U, encrypt U h a)) (h.law_eq h')

/-- A singular key is distributed exactly as a real one. -/
theorem law_encryption_singular (h : H.HasValue 0) (a : F2) : law (encryption H a) = readable N a :=
  law_encryption_eq h Key.hasValue_M₀ a

/-- An invertible key destroys the bit. -/
theorem law_encryption_invertible (h : H.HasValue 1) (a : F2) : law (encryption H a) = lossy N := by
  rw [law_encryption_eq h (hasValue_constant 1), law_prod]
  refine Law.bind_congr _ fun r => law_comp (law_bijective (Finite.injective_iff_bijective.1 ?_)) (Prod.mk _)
  exact (add_left_injective _).comp (vecMul_injective_of_isUnit (isUnit_publicKey (hasValue_constant 1) r))

theorem eveReads_singular (h : H.HasValue 0) (a : F2) (r : Coins N) : eveReads (encryption H a r) = some a := by
  have possible : encryption H a r ∈ (readable N a).support :=
    law_encryption_singular h a ▸ mem_support_law.2 ⟨r, rfl⟩
  obtain ⟨r', same⟩ := mem_support_law.1 possible
  have real : ∃ k, IsSecretKey (encryption (Key.M₀ N) a r').1 k := ⟨_, isSecretKey_real r'.1⟩
  rw [← same, eveReads, dite_eq_left real]
  exact congrArg some (real.choose_spec.decrypts r'.2 a)

theorem eveReads_invertible (h : H.HasValue 1) (a : F2) (r : Coins N) : eveReads (encryption H a r) = none := by
  refine dite_eq_right fun ⟨k, (kernel : publicKey H r.1 *ᵥ k = 0), last⟩ => ?_
  obtain rfl : k = 0 := mulVec_injective_of_isUnit (isUnit_publicKey h r.1) (by rw [kernel, mulVec_zero])
  exact zero_ne_one last

/-! ## A noisy copy -/

theorem hasValue_right_guess (h : H.HasValue a) : (layout H (.guess a)).HasValue 1 :=
  (by decide : ∀ a : F2, a + (a + 1) = 1) a ▸ h.add_corner (a + 1)

theorem hasValue_wrong_guess (h : H.HasValue a) : (layout H (.guess (a + 1))).HasValue 0 :=
  (by decide : ∀ a : F2, a + (a + 1 + 1) = 0) a ▸ h.add_corner (a + 1 + 1)

@[simp] theorem copy_guess (H : Key N) (a g : F2) (r : Coins N) : copy H a (.guess g) r = g := rfl

@[simp] theorem copy_ask (H : Key N) (a : F2) (r : Coins N) : copy H a .ask r = a :=
  (isSecretKey_real r.1).decrypts r.2 a

/-- **A right guess destroys the bit.** In the first row, what Eve sees depends neither on the bit nor on the
program. -/
theorem right_guess_destroys_bit (h : H.HasValue a) : law (view H a (.guess a)) = lossy N :=
  law_encryption_invertible (hasValue_right_guess h) a

/-- **The last two rows look alike.** -/
theorem wrong_guess_looks_like_asking (h : H.HasValue a) : law (view H a (.guess (a + 1))) = law (view H a .ask) :=
  law_encryption_singular (hasValue_wrong_guess h) a

/-- **The copy is right two times out of three**, whatever the value of the program. -/
theorem pr_copy_right (H : Key N) (a : F2) : ((noisyCopy H a).pr fun (_, X) => X = a) = 2 / 3 := by
  have wrong : a + 1 ≠ a := by decide +revert
  rw [noisyCopy, Law.pr_bind, Move.ex_unif_eq a]
  simp only [pr_law, copy_guess, copy_ask, wrong, Law.pr_true, Law.pr_false]
  norm_num

/-- One time in three the view is lossy and the copy is `a`. Otherwise the view is readable and the copy is a coin. -/
theorem ex_noisyCopy (h : H.HasValue a) (φ : View N × F2 → ℝ) : (noisyCopy H a).ex φ =
    1 / 3 * ((lossy N).ex fun v => φ (v, a)) + 2 / 3 * ((readable N a).prod (unif F2)).ex φ := by
  have rows : (noisyCopy H a).ex φ = (((law (view H a (.guess a))).ex fun v => φ (v, a)) +
      ((law (view H a (.guess (a + 1)))).ex fun v => φ (v, a + 1)) +
      (law (view H a .ask)).ex fun v => φ (v, a)) / 3 := by
    rw [noisyCopy, Law.ex_bind, Move.ex_unif_eq a]
    simp only [ex_law, copy_guess, copy_ask]
  have asking : law (view H a .ask) = readable N a := rfl
  rw [rows, right_guess_destroys_bit h, wrong_guess_looks_like_asking h, asking, Law.ex_prod' (readable N a),
    ex_unif_F2]
  rcases F2.eq_zero_or_one a with rfl | rfl <;> simp only [zero_add, CharTwo.add_self_eq_zero] <;> ring

/-- **Reading the bit teaches Eve nothing about the mask.** She reads `a` two times out of three. Given that she does,
the copy is a fair coin, independent of all that she sees. -/
theorem copy_is_coin_when_read (h : H.HasValue a) : ((noisyCopy H a).pr fun (v, _) => eveReads v = some a) = 2 / 3 ∧
    ((noisyCopy H a).cond fun (v, _) => eveReads v = some a) = (readable N a).prod (unif F2) := by
  have restricted (φ : View N × F2 → ℝ) : ((noisyCopy H a).ex fun s => if eveReads s.1 = some a then φ s else 0) =
      2 / 3 * ((readable N a).prod (unif F2)).ex φ := by
    rw [ex_noisyCopy h, ← right_guess_destroys_bit h]
    simp only [readable, Law.ex_prod, ex_law, eveReads_invertible (hasValue_right_guess h), view,
      eveReads_singular Key.hasValue_M₀, reduceCtorEq, ite_true, ite_false, Law.ex_const, mul_zero, zero_add]
  have often : ((noisyCopy H a).pr fun s => eveReads s.1 = some a) = 2 / 3 := by
    rw [Law.pr_eq, restricted, Law.ex_const, mul_one]
  refine ⟨often, Law.ext' fun φ => (Law.ex_cond (E := fun s : View N × F2 => eveReads s.1 = some a) ?_ φ).trans ?_⟩
  · rw [often]
    norm_num
  · rw [often, restricted]
    ring

/-- **The table** holds for any matrix whose value is the bit. -/
theorem followsTable (h : H.HasValue a) : FollowsTable H a where
  guesses_right r := ⟨rfl, eveReads_invertible (hasValue_right_guess h) a r⟩
  guesses_wrong r := ⟨rfl, eveReads_singular (hasValue_wrong_guess h) a r⟩
  asks r := ⟨copy_ask H a r, eveReads_singular Key.hasValue_M₀ a r⟩
  destroys _ _ h' := (right_guess_destroys_bit h).trans (right_guess_destroys_bit h').symm
  look_alike := wrong_guess_looks_like_asking h
  two_thirds := pr_copy_right H a
  fair_coin := (copy_is_coin_when_read h).2

/-! ## The basic exchange -/

/-- The three messages of an exchange. -/
structure Messages (N : ℕ) where
  key : Key N
  reply : Str (N + 1)
  vote : F2

/-- **Construction 8.1.** The vote is the bit `κ` of `𝒬`, masked by its copy of `a`. -/
def messages (H : Key N) (κ a : F2) (move : Move) (r : Coins N) : Messages N :=
  ⟨(view H a move r).1, (view H a move r).2, κ + copy H a move r⟩

/-- The distribution of the messages of a basic exchange. -/
def basic (H : Key N) (κ a : F2) : Law (Messages N) := (unif Move).bind fun move => law (messages H κ a move)

theorem basic_eq_map (H : Key N) (κ a : F2) : basic H κ a = (noisyCopy H a).map fun ((U, w), X) => ⟨U, w, κ + X⟩ := rfl

/-- The vote plus `a` is `κ` whenever the copy is right. -/
theorem pr_vote_right (H : Key N) (κ a : F2) : ((basic H κ a).pr fun m => m.vote + a = κ) = 2 / 3 := by
  rw [basic_eq_map, Law.pr_map, ← pr_copy_right H a]
  exact Law.pr_congr _ fun s => (by decide : ∀ κ X a : F2, κ + X + a = κ ↔ X = a) κ s.2 a

/-- The messages say nothing about the program but its value. -/
theorem basic_eq_constant (h : H.HasValue b) (κ a : F2) : basic H κ a = basic (constant N b) κ a :=
  Law.bind_congr _ fun
    | .guess g => congrArg (Law.map · fun v : View N => Messages.mk v.1 v.2 (κ + g))
        (law_encryption_eq (h.add_corner (g + 1)) ((hasValue_constant b).add_corner (g + 1)) a)
    | .ask => rfl

/-! ## The exchange in reverse order -/

/-- The reduction draws the messages first, with a uniform vote `σ` and with no knowledge of `κ`. It then describes
`a` as a label `α κ + β`, by the pair `(α, β)`. After a right guess `a = κ + σ`. In the other two cases `a` is
independent of `κ`, so the reduction tosses a coin for it. -/
def backwards (N : ℕ) : Law (Messages N × F2 × F2) :=
  (unif F2).bind fun σ => (coin (1 / 3)).bind fun
    | true => (lossy N).map fun (U, w) => (⟨U, w, σ⟩, (1, σ))
    | false => (unif F2).bind fun a => (readable N a).map fun (U, w) => (⟨U, w, σ⟩, (0, a))

/-- **Lemma 8.2.** If `a` is uniform and the program has the value `a`, then the messages and `a` can be sampled in
reverse order. -/
theorem ideal_eq_backwards (κ : F2) : ((unif F2).bind fun a => (basic (constant N a) κ a).map (·, a)) =
    (backwards N).map fun (m, α, β) => (m, α * κ + β) := by
  refine Law.ext' fun φ => ?_
  simp only [backwards, basic_eq_map, Law.ex_bind, Law.ex_map, ex_noisyCopy (hasValue_constant _),
    Law.ex_prod' (readable N _), ex_unif_F2, ex_coin (p := 1 / 3) (by norm_num) (by norm_num)]
  rcases F2.eq_zero_or_one κ with rfl | rfl <;>
    simp only [zero_add, add_zero, mul_zero, mul_one, CharTwo.add_self_eq_zero] <;> ring

end Exchange

theorem guess_or_ask : GuessOrAsk := by
  refine ⟨fun ℓ d f shallow => ?_, fun _ _ _ => Exchange.followsTable⟩
  rw [hasCircuitOfDepth_iff, Nat.floor_natCast] at shallow
  obtain ⟨H, entries, values⟩ := shallow.hasProgram.exists_matrix
  have free {g : Str ℓ → F2} (h : HasDepth (coords _) 0 g) : (∃ l, ∀ x, g x = x l) ∨ ∃ c, ∀ x, g x = c := by
    cases h with
    | input h => exact .inl (h.imp fun _ e x => (congrFun e x).symm)
    | const c => exact .inr ⟨c, fun _ => rfl⟩
  exact ⟨H, fun i j => free (entries i j), values⟩

end LogDepthKeys
