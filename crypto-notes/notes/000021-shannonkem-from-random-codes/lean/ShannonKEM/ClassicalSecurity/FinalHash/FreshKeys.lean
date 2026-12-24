import ShannonKEM.Background.Circuits.CircuitsOnWires
import ShannonKEM.GeneralForm.Corruptions
import ShannonKEM.Specification.Sampler.FromRanks
/-!
# The hashes of uniform pre-keys are as good as uniform keys

The inputs of the final hash have a prefix of their own, so the rest of the game does not depend on its
values. If the pre-keys are distinct, the shared keys are therefore fresh uniform strings until one of
those inputs is hashed. That takes a guess of a pre-key, and each guess names one salt.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Cca
open Classical Sum

/-- What an attacker faces, apart from the hash functions and the `S` shared keys. -/
structure Surroundings (lm : ℕ) (K C J : Type) (S : ℕ) where
  /-- Her input, given the shared keys. -/
  input : (Fin S → SharedKey) → J → Bit
  /-- The digests of the challenge ciphertexts. -/
  digest : Fin S → Fin 448 → Bit
  /-- The input of the final hash in a decapsulation. -/
  point : K → (C → Bit) → HashInput lm → Bit
  /-- The answer to a decapsulation query, given the value of that hash. -/
  answer : K → (C → Bit) → Block → DecapsAnswer → Bit

variable {B K C ι J : Type} {S h h' d T lm : ℕ} {H H' : Hash lm} {G : LongHash B}

/-- Two hash functions agree for all the uses that come before the final hash. -/
def AgreeBeforeFinalHash (H H' : Hash lm) : Prop :=
  ∀ d j a y v, d < 20 → j < 2 ^ 56 → H' (hashInput d j a y v) = H (hashInput d j a y v)

namespace Surroundings
variable (Z : Surroundings lm K C J S)

/-- The attacker `E` accepts when she is given these keys. -/
def Accepts (E : Attacker lm B K C Unit J) (H : Hash lm) (G : LongHash B) (keys : Fin S → SharedKey) :
    Prop :=
  E.run H G (fun k c => Z.answer k c (H (Z.point k c))) (Z.input keys) (fun _ => []) () = 1

/-- The shared keys for the pre-keys `κ` and the salts `σ`. -/
def hashedKeys (H : Hash lm) (κ : Fin S → Bytes40) (σ : Fin S → Fin 256 → Bit) (s : Fin S) :
    SharedKey :=
  fun i => H (finalInput (κ s) (σ s) (Z.digest s)) ⟨i, by omega⟩

/-- During the run, `H` is evaluated at an input with the property `p`, by the attacker herself or in a
decapsulation. -/
def Reads (H : Hash lm) (G : LongHash B) (p : (HashInput lm → Bit) → Prop) :
    {ι : Type} → Attacker lm B K C Unit ι → (ι → Bit) → Memory → Prop
  | _, .out _, _, _ => False
  | _, .gate op i j M, x, m => Reads H G p M (fun o => o.elim (op (x i) (x j)) x) m
  | _, .load r address _ M, x, m =>
    Reads H G p M (Sum.elim (fun i => (m (r, address.map x)).getD i 0) x) m
  | _, .store r address word M, x, m =>
    Reads H G p M x fun place => if place = (r, address.map x) then word.map x else m place
  | _, .hash σ M, x, m => p (x ∘ σ) ∨ Reads H G p M (Sum.elim (H (x ∘ σ)) x) m
  | _, .long σ M, x, m => Reads H G p M (Sum.elim (G (x ∘ σ)) x) m
  | _, .dec k σ M, x, m =>
    p (Z.point k (x ∘ σ)) ∨ Reads H G p M (Sum.elim (Z.answer k (x ∘ σ) (H (Z.point k (x ∘ σ)))) x) m

/-- A run does not notice a change of the hash function at inputs that it does not read. -/
theorem run_eq_of_not_reads {p : (HashInput lm → Bit) → Prop} (same : ∀ q, ¬ p q → H' q = H q)
    (M : Attacker lm B K C Unit ι) {x m} (unread : ¬ Z.Reads H G p M x m) :
    M.run H' G (fun k c => Z.answer k c (H' (Z.point k c))) x m =
      M.run H G (fun k c => Z.answer k c (H (Z.point k c))) x m := by
  induction M generalizing m with
  | out _ => rfl
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih | long _ _ ih => exact ih unread
  | hash σ M ih | dec k σ M ih =>
    rw [Attacker.run, Attacker.run, same _ fun now => unread (.inl now)]
    exact ih fun later => unread (.inr later)

/-- If a random set contains each input with probability at most `c`, then a run that knows nothing about
the set reads from it with probability at most `c` for each `h` of its cost. -/
theorem mul_pr_reads_le {Ω : Type} [Finite Ω] [Nonempty Ω] (p : Ω → (HashInput lm → Bit) → Prop) {c : ℚ}
    (sparse : ∀ q, (Pr fun ω => p ω q) ≤ c) (price : h ≤ d) (M : Attacker lm B K C Unit ι) (x m) :
    h * (Pr fun ω => Z.Reads H G (p ω) M x m) ≤ M.cost h h' d * c := by
  have hc : 0 ≤ c := (avg_nonneg fun _ => ind_nonneg _).trans (sparse 0)
  have query (q) {later : Ω → Prop} {rest cost : ℕ} (ih : h * Pr later ≤ rest * c) (le : rest + h ≤ cost) :
      h * (Pr fun ω => p ω q ∨ later ω) ≤ cost * c := by
    have union : (Pr fun ω => p ω q ∨ later ω) ≤ (Pr fun ω => p ω q) + Pr later :=
      (avg_le fun _ => ind_or id).trans_eq (avg_add ..)
    have le : (rest + h : ℚ) ≤ cost := mod_cast le
    linear_combination (h : ℚ) * (union + sparse q) + ih + c * le
  induction M generalizing m with
  | out _ =>
    simp only [Reads, Pr, ind_neg id, avg_const, mul_zero]
    positivity
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih | long _ _ ih =>
    exact (ih _ _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right ..)) hc)
  | hash σ M ih | dec k σ M ih => exact query _ (ih _ _) (by simp only [Attacker.cost]; omega)

end Surroundings

/-! ## The inputs of the final hash for the challenges -/

/-- A challenge, and any digest: the three fields of a hash input over which a digest is spread. -/
abbrev FinalPlace (lm S : ℕ) : Type := Fin S × (Fin 256 → Bit) × (Fin lm → Bit) × Fin (2 ^ 56)

/-- Challenge `s` with its own digest. -/
def Surroundings.place (Z : Surroundings lm K C J S) (s : Fin S) : FinalPlace lm S :=
  (s, fun i => bitAt (Z.digest s) (lm + i), fun i => bitAt (Z.digest s) i,
    ⟨_, Scheme.num_lt 56 fun i => bitAt (Z.digest s) (lm + 256 + i)⟩)

/-- The shared keys, if the final hash has the values `F`. -/
def Surroundings.keysFrom (Z : Surroundings lm K C J S) (F : FinalPlace lm S → Block) (s : Fin S) :
    SharedKey :=
  fun i => F (Z.place s) ⟨i, by omega⟩

theorem Surroundings.unif_keysFrom (Z : Surroundings lm K C J S) : Unif Z.keysFrom :=
  (unif_restrict (X := Bit) (e := fun i : Fin keyBits => (⟨i, by omega⟩ : Fin 1088))
    fun _ _ same => Fin.ext (congrArg Fin.val same :)).pi.comp
      (unif_restrict (e := Z.place) fun _ _ => congrArg Prod.fst)

variable (κ : Fin S → Bytes40) (σ : Fin S → Fin 256 → Bit)

/-- The hash input with the pre-key and the salt of a challenge, and a given digest. -/
def inputAtPlace (a : FinalPlace lm S) : HashInput lm → Bit :=
  hashInput 20 a.2.2.2 (κ a.1) a.2.1 (Sum.elim (σ a.1) a.2.2.1)

/-- A hash input has the salt and the pre-key of some challenge. -/
def GuessesPreKey (q : HashInput lm → Bit) : Prop :=
  ∃ s, σ s = (q ∘ inr) ∘ inl ∧ κ s = ((q ∘ inl) ∘ inl) ∘ inr

theorem inputAtPlace_injective (distinct : ∀ a b, κ a = κ b → a = b) (a b : FinalPlace lm S)
    (same : inputAtPlace κ σ a = inputAtPlace κ σ b) : a = b := by
  simp only [inputAtPlace, hashInput, Sum.elim_eq_iff] at same
  obtain ⟨⟨⟨number, preKey⟩, link⟩, -, message⟩ := same
  exact Prod.ext (distinct _ _ preKey) <| Prod.ext link <| Prod.ext message <|
    Fin.ext (prefixBits_inj (by decide) a.2.2.2.2 b.2.2.2.2 number).2

theorem agree_extend_inputAtPlace (H : Hash lm) (F : FinalPlace lm S → Block) :
    AgreeBeforeFinalHash H (Function.extend (inputAtPlace κ σ) F H) := by
  refine fun use j _ _ _ before small => extend_off (fun a same => ?_) _ _
  simp only [inputAtPlace, hashInput, Sum.elim_eq_iff] at same
  have := (prefixBits_inj (by omega) a.2.2.2.2 small same.1.1.1).1
  omega

/-- A guess can be right for only one challenge, unless two salts collide. -/
theorem pr_guessesPreKey_le (q : HashInput lm → Bit) : (Pr fun κ => GuessesPreKey κ σ q) ≤
    (1 + S * ind (¬ ∀ s s', σ s = σ s' → s = s')) * (Nat.card Bytes40 : ℚ)⁻¹ :=
  calc _ ≤ avg fun κ : Fin S → Bytes40 =>
        ∑ s, ind (σ s = (q ∘ inr) ∘ inl ∧ κ s = ((q ∘ inl) ∘ inl) ∘ inr) := avg_le fun κ => ind_exists_le_sum _
    _ = (∑ s, ind (σ s = (q ∘ inr) ∘ inl)) * (Nat.card Bytes40 : ℚ)⁻¹ := by
      simp only [avg_sum, Finset.sum_mul, ind_and, avg_mul]
      exact Fintype.sum_congr _ _ fun s => congrArg _ (pr_seed_eq s _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_ind_le_of_same_salt σ (σ · = (q ∘ inr) ∘ inl) fun _ _ a b => a.trans b.symm)
      card_inv_nonneg

attribute [local irreducible] avg
variable (E : Attacker lm B K C Unit J) (G) (Z : Hash lm → Surroundings lm K C J S)
  (independent : ∀ H H', AgreeBeforeFinalHash H H' → Z H' = Z H)
include independent

/-- For distinct pre-keys, draw the final hashes `F` of the challenges apart from `H`. The attacker
notices only if she guesses a pre-key. -/
theorem near_keysFrom (distinct : ∀ a b, κ a = κ b → a = b) :
    Near (avg fun H => ind ((Z H).Accepts E H G ((Z H).hashedKeys H κ σ)))
      (avg fun H => avg fun F => ind ((Z H).Accepts E H G ((Z H).keysFrom F)))
      (avg fun H => avg fun F =>
        ind ((Z H).Reads H G (GuessesPreKey κ σ) E ((Z H).input ((Z H).keysFrom F)) fun _ => [])) := by
  have injective := inputAtPlace_injective (lm := lm) κ σ distinct
  rw [avg_extend injective]
  refine near_avg fun H => near_avg fun F => near_ind fun unread => ?_
  have keys : (Z H).hashedKeys (Function.extend (inputAtPlace κ σ) F H) κ σ = (Z H).keysFrom F :=
    funext₂ fun s i => congrFun (extend_on injective H F ((Z H).place s)) _
  have elsewhere (q) (wrong : ¬ GuessesPreKey κ σ q) : Function.extend (inputAtPlace κ σ) F H q = H q :=
    extend_off (by rintro a rfl; exact wrong ⟨a.1, rfl, rfl⟩) _ _
  rw [independent H _ (agree_extend_inputAtPlace κ σ H F), keys, Surroundings.Accepts,
    (Z H).run_eq_of_not_reads elsewhere E unread, Surroundings.Accepts]

/-- **Hashes of uniform pre-keys are as good as uniform keys**, up to a collision of two pre-keys, and
`T / h` guesses of one. -/
theorem near_fresh_keys (query : 0 < h) (price : h ≤ d) (cost : E.cost h h' d ≤ T) :
    Near (avg fun κ => avg fun H => ind ((Z H).Accepts E H G ((Z H).hashedKeys H κ σ)))
      (avg fun keys => avg fun H => ind ((Z H).Accepts E H G keys))
      ((Nat.card Bytes40 : ℚ)⁻¹ * (S * S) +
        T / h * ((1 + S * ind (¬ ∀ s s', σ s = σ s' → s = s')) * (Nat.card Bytes40 : ℚ)⁻¹)) := by
  let separate := avg fun H => avg fun F => ind ((Z H).Accepts E H G ((Z H).keysFrom F))
  let guessed (κ) := avg fun H => avg fun F =>
    ind ((Z H).Reads H G (GuessesPreKey κ σ) E ((Z H).input ((Z H).keysFrom F)) fun _ => [])
  have uniform : (avg fun keys => avg fun H => ind ((Z H).Accepts E H G keys)) =
      avg fun _ : Fin S → Bytes40 => separate := by
    rw [avg_const, avg_comm]
    exact avg_congr fun H => ((Z H).unif_keysFrom _).symm
  have near (κ) : Near (avg fun H => ind ((Z H).Accepts E H G ((Z H).hashedKeys H κ σ))) separate
      (ind (¬ ∀ a b, κ a = κ b → a = b) + guessed κ) := by
    by_cases distinct : ∀ a b, κ a = κ b → a = b
    · rw [ind_neg (not_not_intro distinct), zero_add]
      exact near_keysFrom G κ σ E Z independent distinct
    · have any {a b c : ℚ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c) : Near a b (1 + c) :=
        ⟨by linarith, by linarith⟩
      rw [ind_pos distinct]
      exact any (avg_01 fun _ => ind_01 _) (avg_01 fun _ => avg_01 fun _ => ind_01 _)
        (avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _)
  -- With uniform keys, her run does not depend on the pre-keys.
  have rarely : avg guessed ≤
      T / h * ((1 + S * ind (¬ ∀ s s', σ s = σ s' → s = s')) * (Nat.card Bytes40 : ℚ)⁻¹) := by
    refine (avg_comm _).trans_le (avg_le_const fun H => (avg_comm _).trans_le (avg_le_const fun F => ?_))
    have := ind_nonneg (¬ ∀ s s', σ s = σ s' → s = s')
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    exact ((Z H).mul_pr_reads_le (h' := h') (GuessesPreKey · σ) (pr_guessesPreKey_le σ) price E _ _).trans
      (by gcongr)
  rw [uniform]
  exact (near_avg near).le ((avg_add ..).trans_le
    (add_le_add (Pr_collision_le (φ := fun κ : Bytes40 => κ) fun _ => rfl) rarely))

end ShannonKEM.Transform.Cca
