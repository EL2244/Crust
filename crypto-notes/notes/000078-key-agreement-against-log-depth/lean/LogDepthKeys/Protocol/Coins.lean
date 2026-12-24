import LogDepthKeys.Basic
import LogDepthKeys.Protocol.Exchange
import LogDepthKeys.Protocol.AffineIn

/-!
# The basic exchange, played with coins

Coins cannot choose among three moves exactly, so `𝒬` tosses `τ` of them and counts the ones modulo 3. (The paper takes
the residue of a `τ`-bit integer, with the same error.) Each of the three messages is then an affine function of what
came before, with coefficients of small depth in the sender's coins.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Matrix

variable {X : Type} {N τ k : ℕ}

/-! ## Choosing a move -/

namespace Move

def ofNat (n : ℕ) : Move := if n % 3 = 0 then .guess 0 else if n % 3 = 1 then .guess 1 else .ask

def ofCoins (r : Str τ) : Move := ofNat #{l | r l = 1}

/-- One more coin adds 0 or 1 to the number of ones. -/
theorem ex_count_succ (φ : ℕ → ℝ) : ((unif (Str (τ + 1))).ex fun r => φ #{l | r l = 1}) =
    (((unif (Str τ)).ex fun r => φ #{l | r l = 1}) + (unif (Str τ)).ex fun r => φ (#{l | r l = 1} + 1)) / 2 := by
  rw [← ex_law (fun r : Str (τ + 1) => #{l | r l = 1}), law_finCons, Law.ex_bind, ex_unif_F2]
  simp only [ex_law, Fin.card_filter_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_ne_one, ite_false, ite_true]

/-- Each coin halves the deviation from uniform, since two residues out of three miss it by as much as the third. -/
theorem abs_ex_sub_le {φ : ℕ → ℝ} {p : ℝ} (mean : ∀ n, φ n + φ (n + 1) + φ (n + 2) = 3 * p)
    (bound : ∀ n, |φ n - p| ≤ 1) : |((unif (Str τ)).ex fun r => φ #{l | r l = 1}) - p| ≤ 1 / 2 ^ τ := by
  induction τ generalizing φ with
  | zero => simpa using bound 0
  | succ τ ih =>
    have third := abs_le.1 (ih (φ := fun n => φ (n + 2)) (fun n => mean (n + 2)) fun n => bound (n + 2))
    have all := (unif (Str τ)).ex_congr fun r => mean #{l | r l = 1}
    rw [Law.ex_add, Law.ex_add, Law.ex_const] at all
    rw [ex_count_succ, pow_succ, ← div_div, abs_le]
    constructor <;> linarith [third.1, third.2]

/-- The move is within the statistical distance `2 ^ (-τ)` of uniform. -/
theorem close_ofCoins : Close (1 / 2 ^ τ) (law (ofCoins (τ := τ))) (unif Move) := by
  classical
  intro E
  rw [pr_law, Law.pr_eq]
  refine abs_ex_sub_le (φ := fun n => if E (ofNat n) then 1 else 0) (fun n => ?_) fun n => ?_
  · rw [Law.pr_eq, ex_unif_eq 0, zero_add]
    obtain h | h | h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    all_goals
      simp +decide only [ofNat, Nat.add_mod n, h, ite_true, ite_false]
      ring
  · have := (unif Move).pr_nonneg E
    have := (unif Move).pr_le_one E
    split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

end Move

namespace Exchange

/-! ## The exchange as a function of bits -/

/-- The coins of `𝒬` for one exchange: `τ` for its move, and then the entries of `R₁` and of `R₂`. -/
abbrev AskerCoin (N τ : ℕ) : Type := Fin τ ⊕ Fin (N + 1) × Fin (N + 1) ⊕ Fin (N + 1)

/-- On the left are the coins of `𝒬`. On the right are those with which `𝒫` encrypts. -/
abbrev Coin (N τ : ℕ) : Type := AskerCoin N τ ⊕ Fin (N + 1)

def moveOf (r : Coin N τ → F2) : Move := .ofCoins fun l => r (.inl (.inl l))

def keyCoinsOf (r : Coin N τ → F2) : KeyCoins N :=
  (fun p => r (.inl (.inr (.inl p))), fun i => r (.inl (.inr (.inr i))))

def withCoins (H : Key N) (κ a : F2) (r : Coin N τ → F2) : Messages N :=
  messages H κ a (moveOf r) (keyCoinsOf r, fun i => r (.inr i))

theorem close_withCoins (H : Key N) (κ a : F2) : Close (1 / 2 ^ τ) (law (withCoins (τ := τ) H κ a)) (basic H κ a) := by
  have first_the_move : law (withCoins (τ := τ) H κ a) =
      (law (Move.ofCoins (τ := τ))).bind fun move => law (messages H κ a move) := by
    have split {ι κ : Type} [Finite ι] [Finite κ] :
        unif (ι ⊕ κ → F2) = (unif (ι → F2)).bind fun r => (unif (κ → F2)).map (Sum.elim r) := law_sumElim id
    simp only [law, split, unif_prod, Law.bind_map, Law.map_bind, Law.bind_bind, Law.map_map]
    rfl
  rw [first_the_move]
  exact Move.close_ofCoins.bind_left _

/-- The positions of the bits that are sent in one exchange. -/
inductive Bit (N : ℕ)
  | key (i j : Fin (N + 1))
  | reply (j : Fin (N + 1))
  | vote
  deriving Fintype

/-- The message of the exchange to which a bit belongs. -/
@[simp] def Bit.turn : Bit N → ℕ
  | .key _ _ => 0
  | .reply _ => 1
  | .vote => 2

def Messages.bit (m : Messages N) : Bit N → F2
  | .key i j => m.key i j
  | .reply j => m.reply j
  | .vote => m.vote

theorem card_coin_add_card_bit_le (hN : N + 1 ≤ 2 ^ k) (hτ : τ ≤ 2 ^ k) :
    Fintype.card (Coin N τ) + Fintype.card (Bit N) ≤ 2 ^ (2 * k + 3) := by
  have square : (N + 1) * (N + 1) ≤ 2 ^ (2 * k) := Size.mul hN hN (by omega)
  have linear : 2 ^ k ≤ 2 ^ (2 * k) := Size.mono le_rfl (by omega)
  have bits : Fintype.card (Bit N) = (N + 1) * (N + 1) + (N + 1 + 1) :=
    (Fintype.card_congr (proxy_equiv% (Bit N))).symm.trans (by simp)
  rw [bits, pow_add]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-! ## Each message is affine in the one before -/

variable {coins S : Set (X → F2)} {H : X → Key N} {κ a : X → F2} {r : X → Coin N τ → F2}

/-- Any function of the move is shallow, since it is a symmetric function of `τ` coins. -/
theorem hasDepth_moveOf (hτ : τ ≤ 2 ^ k) (own : ∀ c, (r · (.inl c)) ∈ coins) (φ : Move → F2) :
    HasDepth coins (10 * k + 4) fun x => φ (moveOf (r x)) :=
  (HasDepth.symmetric (d := 0) (φ ∘ Move.ofNat) (by simpa using hτ) fun l => .input (own (.inl l))).mono (by omega)

/-- The key is affine in the entries of `H`, so it is written down without running the program. -/
theorem affineIn_key (hN : N + 1 ≤ 2 ^ k) (hτ : τ ≤ 2 ^ k) (own : ∀ c, (r · (.inl c)) ∈ coins)
    (hH : ∀ i j, HasDepth coins k (H · i j) ∨ (H · i j) ∈ S) (i j : Fin (N + 1)) :
    AffineIn coins (12 * k + 7) S (2 * k) fun x => (withCoins (H x) (κ x) (a x) (r x)).key i j := by
  -- The entry `(i, j)` of `R₁ G R₂` is a sum over the entries `p` of `G`, with these weights.
  let weight (p : Fin (N + 1) × Fin (N + 1)) (x : X) : F2 :=
    Key.R₁ (keyCoinsOf (r x)).1 i p.1 * Key.R₂ (keyCoinsOf (r x)).2 p.2 j
  have coefficient (φ : Move → F2) (p) : HasDepth coins (10 * k + 5) fun x => φ (moveOf (r x)) * weight p x := by
    refine (hasDepth_moveOf hτ own φ).mul (.mul ?_ ?_)
    · simp only [Key.R₁, of_apply]
      split_ifs
      exacts [.const 1, .input (own _), .const 0]
    · simp only [Key.R₂, Key.secret, updateCol_apply, Function.update_apply]
      split_ifs
      exacts [.const 1, .input (own _), .const _]
  have few : Fintype.card (Fin (N + 1) × Fin (N + 1)) ≤ 2 ^ (2 * k) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Size.mul hN hN (by omega)
  have affine := AffineIn.sum_labels few (coefficient fun m => if m = .ask then 0 else 1)
    (fun p => coefficient (layout 0 · p.1 p.2) p) fun p => (hH p.1 p.2).imp_left (·.mono (by omega))
  refine (affine.mono (by omega) le_rfl).congr fun x => ?_
  simp only [withCoins, messages, view, encryption, publicKey, Matrix.mul_apply, sum_mul, Fintype.sum_prod_type_right,
    weight]
  refine sum_congr rfl fun l _ => sum_congr rfl fun l' _ => ?_
  cases moveOf (r x)
  all_goals
    simp only [layout, Matrix.add_apply, Matrix.zero_apply, reduceCtorEq, ite_true, ite_false]
    ring

/-- The reply is affine in the key. -/
theorem affineIn_reply (hN : N + 1 ≤ 2 ^ k) (own : ∀ c, (r · (.inr c)) ∈ coins) (ha : HasDepth coins k a)
    (heard : ∀ i j, (fun x => (withCoins (H x) (κ x) (a x) (r x)).key i j) ∈ S) (j : Fin (N + 1)) :
    AffineIn coins k S k fun x => (withCoins (H x) (κ x) (a x) (r x)).reply j := by
  refine ⟨Fin (N + 1), inferInstance, _, _, _, by simpa using hN, fun i => .input (own i),
    ha.const_mul (if j = Fin.last N then 1 else 0), fun i => heard i j, fun x => ?_⟩
  simp [withCoins, messages, view, encryption, encrypt, vecMul, dotProduct, Pi.single_apply]

/-- The vote is affine in the reply. -/
theorem affineIn_vote (hN : N + 1 ≤ 2 ^ k) (hτ : τ ≤ 2 ^ k) (own : ∀ c, (r · (.inl c)) ∈ coins) (hκ : κ ∈ coins)
    (heard : ∀ j, (fun x => (withCoins (H x) (κ x) (a x) (r x)).reply j) ∈ S) :
    AffineIn coins (10 * k + 5) S k fun x => (withCoins (H x) (κ x) (a x) (r x)).vote := by
  have secret (j) : HasDepth coins (10 * k + 4) fun x => Key.secret (keyCoinsOf (r x)).2 j := by
    simp only [Key.secret, Function.update_apply]
    split_ifs
    exacts [.const 1, .input (own _)]
  refine ⟨Fin (N + 1), inferInstance, _, _, _, by simpa using hN,
    fun j => (hasDepth_moveOf hτ own fun m => if m = .ask then 1 else 0).mul (secret j),
    (HasDepth.input hκ).add (hasDepth_moveOf hτ own fun | .guess g => g | .ask => 0), heard, fun x => ?_⟩
  simp only [withCoins, messages]
  cases moveOf (r x) with
  | guess g => simp
  | ask => simp [copy, dotProduct, add_comm, mul_comm, -copy_ask]

/-- All three messages together. Each party reads only its own coins, and `heard t`, which is what was sent before the
message `t` of the exchange. -/
theorem affineIn_bit {asker knower : Set (X → F2)} {heard : ℕ → Set (X → F2)} (hN : N + 1 ≤ 2 ^ k) (hτ : τ ≤ 2 ^ k)
    (askerCoins : ∀ c, (r · (.inl c)) ∈ asker) (hκ : κ ∈ asker)
    (hH : ∀ i j, HasDepth asker k (H · i j) ∨ (H · i j) ∈ heard 0)
    (knowerCoins : ∀ c, (r · (.inr c)) ∈ knower) (ha : HasDepth knower k a)
    (sent : ∀ b, (fun x => (withCoins (H x) (κ x) (a x) (r x)).bit b) ∈ heard (b.turn + 1)) :
    ∀ b : Bit N, AffineIn (if b.turn = 1 then knower else asker) (12 * k + 7) (heard b.turn) (2 * k)
      fun x => (withCoins (H x) (κ x) (a x) (r x)).bit b
  | .key i j => affineIn_key hN hτ askerCoins hH i j
  | .reply j => (affineIn_reply hN knowerCoins ha (fun i j => sent (.key i j)) j).mono (by omega) (by omega)
  | .vote => (affineIn_vote hN hτ askerCoins hκ fun j => sent (.reply j)).mono (by omega) (by omega)

end Exchange

end LogDepthKeys
