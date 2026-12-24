import ShannonKEM.Bridge.Game
import ShannonKEM.Bridge.Assumption
import ShannonKEM.Specification
/-!
# The main theorem, from the general one

The general bound for one key is the attacker's cost, with the overheads, times an advantage for
each step. The master seed adds a little to that advantage, and the sum stays below that of key
search.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
open Sum Params MasterSeedStep
open Scheme (Coding Weights)
variable {P : Params} {Y : ParameterSet}

/-- The constants of the general theorem, attached to `P`. -/
abbrev withParams (Y : ParameterSet) (P : Params) : ParameterSet :=
  { Y with code := P.code, k := P.k, ta := P.t, tb := P.t, m := P.m, κ := P.κ, overlap := P.overlap }

theorem exists_coding (theorems : (withParams Y P).Theorems) (room : 8 ≤ P.t ∧ P.ℓA ≤ 128)
    (X : P.Implementation) : ∃ C : Coding, (withParams Y P).Admits C ∧ SameDecoder X := by
  let _ : Transform.KeyLength := ⟨0⟩
  obtain ⟨C, admissible, returns⟩ := theorems.decoder.1
    (fun T g y => X.decode (Scheme.streams P.code g) (Scheme.tableLines T) (flat y))
    fun _ _ _ => X.admissible _ _ _
  exact ⟨C, admissible, ⟨admissible.1, room.1, room.2⟩, fun T g y => (returns T g y).2⟩

theorem digestCost [Transform.KeyLength] [Coding] (X : P.Implementation) :
    (general P).DigestCost (digestOf X) (P.digestGates + 2) := by
  obtain ⟨M, costM, circuitM, runM⟩ :=
    circuit_to_program X.pkh (ι := Fin 320 ⊕ (general P).Pk) id (inl 0)
  obtain ⟨N, costN, circuitN, runN⟩ := circuit_to_program X.digest
    (ι := Fin 512 ⊕ Fin 320 ⊕ (general P).Pk ⊕ (general P).Ciphertext)
    (inl ⧺ fun p => inr (inr (inr (layout p)))) (inl 0)
  exact ⟨M, N, ⟨circuitM, circuitN⟩, by have := X.small; omega, fun m =>
    ⟨fun x => runM x m, fun x => (runN x m).trans (congrArg _ (Sum.comp_elim ..))⟩⟩

/-- The sampler and the masks have room, the shared key has 256 to 384 bits, and the charge `d` for
a decapsulation query covers an encryption, the digest, a comparison and three hash queries. -/
abbrev QueryFits (P : Params) (Y : ParameterSet) (d : ℕ) : Prop :=
  (8 ≤ P.t ∧ P.ℓA ≤ 128) ∧ (256 ≤ P.keyLength ∧ P.keyLength ≤ 384) ∧
  Y.encryptionGates + 2 ^ 20 + Y.encryptionQueries * 2 ^ 14 + 1 + (P.digestGates + 2) +
    2 * (1088 + (P.ℓB * (P.k + P.ℓA) + P.fill)) + 3 * 2 ^ 14 ≤ d

/-- The general bound, for one key. -/
theorem expandedGame_le (theorems : (withParams Y P).Theorems) {d W S : ℕ} (fits : QueryFits P Y d)
    (p : Weights) (hW : 0 < W ∧ W ≤ 2 ^ Y.constants.lgWmax) (hard : DecodingIsHard W Y.n Y.r P.t)
    (X : P.Implementation) (hS : S ≤ 2 ^ 64)
    (E : ClassicalProgram (P.attackerQueries (2 ^ 14) d) (P.Challenge S) Unit) :
    |expandedGame X E true - expandedGame X E false| ≤
      (Y.constants.totalCost 1 S (E.cost + 1) (2 ^ 14) (P.digestGates + 2) *
      (dimensions P).advantagePerStep Y.constants p W W 1 1 S (2 ^ 14) + S * S / 2 ^ 318 : ℚ) := by
  obtain ⟨room, key, charge⟩ := fits
  obtain ⟨K, length⟩ : ∃ _ : Transform.KeyLength, P.keyLength = keyBits :=
    ⟨⟨P.keyLength - 256, by omega⟩, show _ = 256 + (P.keyLength - 256) by omega⟩
  obtain ⟨C, admissible, same⟩ := exists_coding theorems room X
  obtain ⟨A, cost, run⟩ :=
    to_attacker length E (challengePosition length) (inr (0, 0)) (2 * Nat.card Empty + 2 ^ 12)
  have positions : Nat.card (general P).Ct = 1088 + (P.ℓB * (P.k + P.ℓA) + P.fill) :=
    show Nat.card (Fin 1088 ⊕ (Fin P.ℓB × (Fin P.k ⊕ Fin P.ℓA) ⊕ Fin P.fill) ⊕ Fin 0) = _ by
      simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.add_zero]
  rw [← positions] at charge
  have bound := (theorems.secure admissible).1 W W p hW hW ⟨hard, hard⟩ 0 Empty
    (fun _ => digestOf X) 1 S (fun _ => 0) Unit (fun _ => 0) (2 ^ 14) _ _ _ d _ A
    (Nat.le_refl _) (Nat.le_refl _) ((theorems.encryption_circuit admissible).1 0 _)
    ((Specification.specified_digest _ (general P) Empty _).2 _ _ _ (digestCost X)) charge cost
  have game (real : Bool) (r : Prop) (hr : r = (real = true)) :
      ((general P).ccaGame (U := 1) (S := S) (fun _ => digestOf X)
      (n := (dimensions P).keyBlocks) id (fun _ => 0) (fun _ : Unit => 0)
      (fun H G D y => ind (A.run H G D y (fun _ => []) () = 1)) r : ℝ) = expandedGame X E real := by
    rw [← ccaGame_eq length X same E real, hr]
    congr 2
    funext H G D y
    exact congrArg (fun out : Bits Unit => ind (out () = 1)) (run H G D y)
  rw [← game true True (by simp), ← game false False (by simp), ← Rat.cast_sub, ← Rat.cast_abs]
  exact Rat.cast_le.2 (le_of_le_of_eq bound (ite_eq_left hS))

theorem advantagePerStep_mono (R : Scheme.Parameters) (C : Scheme.Constants)
    (p : Weights) (W h : ℕ) {S most : ℕ} (le : S ≤ most) :
    R.advantagePerStep C p W W 1 1 S h ≤ R.advantagePerStep C p W W 1 1 most h := by
  have x : (0 : ℚ) < p.x := p.ok.1
  have y : (0 : ℚ) < p.y := p.ok.2.1
  have z : (0 : ℚ) < p.z := p.ok.2.2.1
  have σ : (0 : ℚ) < p.σ := p.ok.2.2.2.2
  unfold Scheme.Parameters.advantagePerStep
  gcongr

/-- The overheads are at most `G` and 2^37 for each key and ciphertext, and the advantage for each
step is below that of key search. -/
abbrev BelowKeySearch (P : Params) (Y : ParameterSet) (p : Weights) (lam G most W : ℕ) : Prop :=
  (0 < W ∧ W ≤ 2 ^ Y.constants.lgWmax) ∧ most ≤ 2 ^ 20 ∧
  (2 ^ Y.constants.lgG ≤ G ∧ 2 ^ Y.constants.s + (P.digestGates + 2) + 2 ^ 14 ≤ 2 ^ 37 ∧
    2 ^ Y.constants.u ≤ 2 ^ 37) ∧
  (dimensions P).advantagePerStep Y.constants p W W 1 1 most (2 ^ 14) ≤ 9 / 10 / 2 ^ lam ∧ lam ≤ 300

/-- Terms of 2^-318 and 2^-384 for each step fit into the last tenth. -/
theorem last_tenth {lam a b : ℕ} (hlam : lam ≤ 300) (ha : 310 ≤ a) (hb : 310 ≤ b)
    {cost S T total : ℝ} (hT : 0 ≤ T) (h₁ : cost ≤ total + 1) (h₂ : S * S ≤ total) (h₃ : 100 + T ≤
    total) : cost * (9 / 10 / 2 ^ lam) + S * S / 2 ^ a + 2 * (1 / 2 ^ b + 1 / 2 ^ b * T) ≤
    total / 2 ^ lam := by
  have small {n : ℕ} (hn : 310 ≤ n) {x : ℝ} (hx : x ≤ total) :
      x / 2 ^ n ≤ total / 2 ^ lam / 2 ^ 10 := by
    rw [div_div, ← pow_add]
    exact div_le_div₀ (by linarith) hx (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have main : cost / 2 ^ lam ≤ 101 / 100 * (total / 2 ^ lam) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have : 0 ≤ total / 2 ^ lam := div_nonneg (by linarith) (by positivity)
  calc _ = 9 / 10 * (cost / 2 ^ lam) + S * S / 2 ^ a + 2 * ((1 + T) / 2 ^ b) := by ring
    _ ≤ _ := by linarith [small ha h₂, small hb (show 1 + T ≤ total by linarith)]

/-- **Theorem 5.1**, for any parameter set whose numbers fit. If decoding is hard, then an attack on one
key and up to `most` ciphertexts does no better than key search. -/
theorem matchesKeySearch (theorems : (withParams Y P).Theorems) {δ δ' cost : ℝ} {lam d G most : ℕ}
    (fits : Correctness.Fits P) (rates : Correctness.KeyRates P δ δ') (W : ℕ) (p : Weights)
    (le : W ≤ cost) (numbers : QueryFits P Y d ∧ BelowKeySearch P Y p lam G most W) :
    ClassicalLevel.MatchesKeySearch ⟨P, ⟨Y.n, Y.r, P.t⟩, lam, d, G⟩ most cost := by
  obtain ⟨query, hW, hmost, ⟨overhead, perCiphertext, perKey⟩, perStep, level⟩ := numbers
  refine fun hard (X : P.Implementation) S hS
    (E : ClassicalProgram (P.attackerQueries _ d) (P.Challenge S) _) => ?_
  -- The general theorem bounds the advantage in the game without a master seed.
  have expanded := (expandedGame_le theorems query p hW (decodingIsHard hard le) X
    (by omega) E).trans (Rat.cast_le.2 (add_le_add (mul_le_mul_of_nonneg_left
    ((advantagePerStep_mono _ _ p W _ hS).trans perStep) (Nat.cast_nonneg _)) le_rfl))
  simp only [Scheme.Constants.totalCost, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat] at expanded
  -- The master seed changes both games very little.
  have seed (real) := abs_le.1 (game_near_expandedGame X E real fits rates (by decide))
  have total {n : ℕ} (h : n ≤ E.cost + G + 2 ^ 37 * (1 + S)) :
      (n : ℝ) ≤ E.cost + G + 2 ^ 37 * (1 + S) := by
    exact_mod_cast h
  have ciphertexts := Nat.mul_le_mul_left S perCiphertext
  have overheads : ((E.cost + 1 + 2 ^ Y.constants.lgG +
      S * (2 ^ Y.constants.s + (P.digestGates + 2) + 2 ^ 14) + 1 * 2 ^ Y.constants.u : ℕ) : ℝ) ≤
      E.cost + G + 2 ^ 37 * (1 + S) + 1 := by
    refine le_trans ?_ (add_le_add (total le_rfl) le_rfl)
    rw [← Nat.cast_succ]
    exact Nat.cast_le.2 (by omega)
  have square := Nat.mul_le_mul_left S (hS.trans hmost)
  refine le_trans ?_ (last_tenth (a := 318) (b := 384) (S := S) level (by decide)
    (by decide) E.cost.cast_nonneg overheads ((Nat.cast_mul S S).ge.trans (total (by omega)))
    (le_trans (by simp) (total (n := 100 + E.cost) (by omega))))
  have triangle {a a' b b' x e : ℝ} (h : |a' - b'| ≤ x) (ha : -e ≤ a - a' ∧ a - a' ≤ e)
      (hb : -e ≤ b - b' ∧ b - b' ≤ e) : |a - b| ≤ x + 2 * e := by
    have := abs_le.1 h
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact triangle expanded (seed true) (seed false)

end ShannonKEM.KEM.Bridge
