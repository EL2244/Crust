import DecodingToLWE.LongLists.BatchEncryption.Definition
import DecodingToLWE.LongLists.BatchEncryption.TwoLayers
import DecodingToLWE.LongLists.BatchEncryption.Votes

/-! # Batch encryption from a short key (Lemma 9.2, Step 1)

Either assumption on decoding gives a first layer with a tiny key, and LPN in a tiny dimension for the second layer. One
number `j` bounds the depth of everything that decryption does. It will be a small multiple of the logarithm of the security
parameter.

To decrypt a bit, recover the LPN secret from the first layer, remove it from the samples that carry the bit, and take a vote. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter Matrix
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable [Subroutines]

/-- There is a first layer with `g` segments, and LPN is hard with its secrets, at a noise rate that votes can correct. Both
resist attacks of size `L`. -/
def HasShortKey (g j L : ℕ) : Prop :=
  ∃ (n : ℕ) (p : ℝ), n ≤ 2 ^ j ∧ Nonempty (FirstLayer g n j ((2 ^ j) ^ 20) L) ∧ Correctable p j ∧
    ∀ (m : Type) [Fintype m], #m ≤ L → ProgramHard (LPN m (Fin n) 𝔽 p).adv L

/-- Binary subset sum with `2 ^ k` rows and `w` lists of length `2 ^ k` is `L`-hard. The pads are made from it. -/
def BinaryListsAreHard (k w L : ℕ) : Prop := ProgramHard (subsetSumIn (Fin (2 ^ k) → 𝔽) (Fin w) (ZMod (2 ^ k))).adv L

/-- **What the assumptions on decoding have to supply** (Section 4.3). Let z = 2 ^ j. For every attacker of size z ^ C there is a
key that resists it, and yet the scheme has size z ^ 20 only. Moreover the key has so few segments `g`, and a binary pad needs so
few summands `w`, that a tree of depth `g` stays small even if each vertex has j² w + 1 children. -/
def ShortKeys : Prop := ∀ R C, 0 < R → R + 20 ≤ C → ∀ᶠ j in atTop, ∃ g w, 0 < g ∧ 0 < w ∧ (j ^ 2 * w + 1) ^ g ≤ 2 ^ j ∧
  HasShortKey g j ((2 ^ j) ^ C) ∧ BinaryListsAreHard (j * R) w ((2 ^ j) ^ C)

/-- The last part of `ShortKeys` follows from the polynomial hardness of binary subset sum with z ^ R rows. -/
theorem BinaryListsAreHard.of_polynomial {w j R C : ℕ} (R0 : 0 < R) (hC : 2 ≤ C) (few : w ≤ 2 ^ j)
    (hard : w * 2 ^ (j * R) ≤ (2 ^ (j * R)) ^ C → BinaryListsAreHard (j * R) w ((2 ^ (j * R)) ^ C)) :
    BinaryListsAreHard (j * R) w ((2 ^ j) ^ C) :=
  have le : 2 ^ j ≤ 2 ^ (j * R) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right j R0)
  have size : w * 2 ^ (j * R) ≤ (2 ^ (j * R)) ^ C :=
    (Nat.mul_le_mul_right _ (few.trans le)).trans ((sq _).ge.trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hC))
  ProgramHard.mono (hard size) (Nat.pow_pos (Nat.two_pow_pos j)) (Nat.pow_le_pow_left le C)

/-! ## Decryption -/

namespace FirstLayer
variable {g n depth M L d : ℕ} (F : FirstLayer g n depth M L) {Bit I : Type} [Fintype Bit] [Fintype I]
  {vote : (I → 𝔽) → 𝔽} {p δ : ℝ}

variable (vote) in
/-- Read the second layer with the secrets `κ`. Each bit of a message is repeated in the samples indexed by `I`. -/
def read (second : Samples 𝔽 (Fin g × F.Seg × Bit × I) (Fin n)) (x : Fin g → F.Seg) (κ : Fin g → Fin n → 𝔽)
    (j : Fin g) (b : Bit) : 𝔽 :=
  vote fun i => second.2 (j, x j, b, i) - second.1 (j, x j, b, i) ⬝ᵥ κ j

theorem read_shallow (votes : Votes vote d p δ) {k : ℕ} (hn : n ≤ 2 ^ k) (j : Fin g) (b : Bit) :
    Shallow (depth + 1 + k + 1 + 3 * d) fun (ct : F.Both (Bit × I)) x => F.read vote ct.2 x (F.dec ct.1 x) j b := by
  have rhs (i : I) : Shallow depth fun (ct : F.Both (Bit × I)) (x : Fin g → F.Seg) => ct.2.2 (j, x j, b, i) :=
    .leaf j (fun v (ct : F.Both (Bit × I)) => ct.2.2 (j, v, b, i)) fun _ _ => by wire; omega
  have row (i : I) (m : Fin n) : Shallow depth fun (ct : F.Both (Bit × I)) (x : Fin g → F.Seg) => ct.2.1 (j, x j, b, i) m :=
    .leaf j (fun v (ct : F.Both (Bit × I)) => ct.2.1 (j, v, b, i) m) fun _ _ => by wire; omega
  have secret (m : Fin n) : Shallow depth fun (ct : F.Both (Bit × I)) x => F.dec ct.1 x j m := (F.shallow j m).fst
  unfold read
  exact votes.shallow_decrypt rhs row secret ((Fintype.card_fin n).trans_le hn)

/-- The first layer opens with probability 1/4, and then all votes are right with probability 4/5. -/
theorem read_correct (votes : Votes vote d p δ) {z : ℕ} (sure : δ ≤ 2⁻¹ ^ z) (few : #(Fin g) * #Bit * 5 ≤ 2 ^ z)
    (x : Fin g → F.Seg) (μ : Fin g → Bit → 𝔽) :
    1 / 5 ≤ (F.encrypt (sparseEntry 𝔽 p) x fun j (r : Bit × I) => μ j r.1).pr fun ct =>
      F.read vote ct.2 x (F.dec ct.1 x) = μ := by
  rw [encrypt, pr_bind, show (1 / 5 : ℝ) = 1 / 4 * (4 / 5) by norm_num]
  refine Law.const_le_ex _ fun κ => ?_
  rw [pr_bind]
  refine mul_le_ex (F.correct x κ) (by norm_num) (fun _ => pr_nonneg _ _) fun first opened => ?_
  simp only [bind_pure_comp, pr_map, opened]
  exact pr_all_right (guess := (F.read vote · x κ)) (fun j b =>
    (votes.pr_wrong (fun i : Fin g × F.Seg × Bit × I => i.2.1 ≠ x i.1) (fun i => κ i.1) (fun i => μ i.1 i.2.2.1)
      (fun i => (j, x j, b, i)) (fun _ _ e => congrArg (·.2.2.2) e) (κ j) (μ j b)
      fun _ => ⟨not_not.2 rfl, rfl, rfl⟩).trans_le sure) few

end FirstLayer

/-- **Lemma 9.2.** A short key gives batch encryption for messages of any polynomial length. -/
theorem HasShortKey.batchEncryption {g j K a : ℕ} {Bit : Type} [Fintype Bit] (key : HasShortKey g j (K ^ (a + 70))) (two : 2 ≤ K)
    (hg : g ≤ K) (hBit : #Bit ≤ K) (size : (2 ^ j) ^ 20 ≤ K) (polynomial : K ^ 5 ≤ 2 ^ 2 ^ j) :
    Nonempty (BatchEncryption g Bit (8 * j + 2) ((2 ^ j) ^ 20) (K ^ a)) := by
  obtain ⟨n, p, hn, ⟨F⟩, rate, lpn⟩ := key
  obtain ⟨I, _, vote, δ, votes, hI, hδ⟩ := rate.votes
  have hz : 2 ^ j ≤ K := (Nat.le_self_pow (by omega) _).trans size
  replace hI : #I ≤ K ^ 4 := hI.trans (Nat.pow_le_pow_left hz 4)
  have := F.short.1.trans size
  have secure := F.secure (R := Bit × I) (β := sparseEntry 𝔽 p) (lpn _ (by poly)) two hg (hn.trans hz) size (by poly) le_rfl
  have correct := F.read_correct (Bit := Bit) votes hδ (le_trans (by poly) polynomial)
  exact ⟨{
    Seg := F.Seg
    Ct := F.Both (Bit × I)
    key := F.key
    enc := fun x μ => F.encrypt (sparseEntry 𝔽 p) x fun s r => μ s r.1
    empty := unif _
    dec := fun ct x => F.read vote ct.2 x (F.dec ct.1 x)
    short := F.short.1
    shallow := fun s b => (F.read_shallow votes hn s b).le (by omega)
    correct := correct
    secure := fun μ => secure fun v s r => μ v s r.1 }⟩

end DecodingToLWE
