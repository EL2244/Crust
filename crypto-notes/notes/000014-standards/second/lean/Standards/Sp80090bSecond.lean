import Standards.Fips202.Fast
import Standards.Sp80038b
import Standards.Sp80090a

/-!
# SP 800-90B, Entropy Sources Used for Random Bit Generation (January 2018), second text

The tests are properties of the samples, and not programs with counters. Samples, rows, columns and ranks are
numbered from 0. Entropies and probabilities lie in a type `R` of numbers, which is `Rat` when the definitions run and
`ℝ` in the theorems, where the clauses with logarithms and roots stand.
-/
namespace Standards.Sp80090bSecond

variable {A R : Type} {n r c : Nat}

/-- 1.3: the natural numbers in `[a, b]`. -/
def interval (a b : Nat) : List Nat := List.range' a (b + 1 - a)

/-! ## 2 The entropy source model -/

/-- 2.2.1: what a noise source gives, one sample after another. The `t`-th call of `next()` yields `s t`. -/
abbrev Samples (A : Type) := Nat → A

/-- 2.3: the three interfaces of a source with states `σ`. The status FALSE comes without data, as `none`. -/
structure Interfaces (σ A : Type) where
  GetEntropy : (bits_of_entropy : Nat) → σ → Option Bits × σ
  GetNoise : (number_of_samples_requested : Nat) → σ → Option (Vector A number_of_samples_requested) × σ
  HealthTest : (type_of_test_requested : Bits) → σ → Bool × σ

/-! ## 3.1 Validation process -/

/-- 3.1.1, item 1, for a dataset made of sets of consecutive samples of these sizes. -/
def EnoughSamples (sizes : List Nat) : Prop := (∀ size ∈ sizes, 1000 ≤ size) ∧ 1000000 ≤ sizes.sum

inductive Track | iid | nonIid
  deriving DecidableEq

/-- 3.1.2: the claim and the verdicts of Section 5. The last is `none` if item 4 does not apply. -/
structure Evidence where
  (claimed sequential row column : Bool)
  conditioned : Option Bool

/-- 3.1.2. -/
def Evidence.Permits (e : Evidence) : Track → Prop
  | .iid => e.claimed ∧ e.sequential ∧ e.row ∧ e.column ∧ e.conditioned ≠ some false
  | .nonIid => True

/-- 3.1.3: the dataset as a bitstring, and the part that may not be ignored. -/
def bitstring (S : List (Vector Bool n)) : Bits := S.flatMap (·.toList)

def bitstring.needed (S : List (Vector Bool n)) : Bits := (bitstring S).take 1000000

/-- 3.1.3: `H_I`. A binary source has no `H_bitstring`. -/
def initialEstimate [Min R] [Mul R] [NatCast R] (n : Nat) (H_original H_submitter : R) : (H_bitstring : Option R) → R
  | some H_bitstring => min H_original (min (n * H_bitstring) H_submitter)
  | none => min H_original H_submitter

/-- 3.1.4.1: `M[i][j]` is sample `j` of restart `i`. -/
abbrev Matrix (A : Type) (r c : Nat) := Vector (Vector A c) r

theorem div_lt {k a b : Nat} (h : k < a * b) : k / b < a ∧ k % b < b :=
  ⟨Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ h), Nat.mod_lt _ (Nat.pos_of_lt_mul_left h)⟩

def rowDataset (M : Matrix A r c) : Vector A (r * c) :=
  .ofFn fun k => have := div_lt k.isLt; M[k.val / c][k.val % c]

def columnDataset (M : Matrix A r c) : Vector A (c * r) :=
  .ofFn fun k => have := div_lt k.isLt; M[k.val % r][k.val / r]

/-- 3.1.4.2, after the sanity check. `none`: no entropy estimate is awarded. -/
def restartEstimate [Min R] [Div R] [NatCast R] [LT R] [DecidableLT R] (H_r H_c H_I : R) : Option R :=
  if min H_r H_c < H_I / (2 : Nat) then none else some (min H_r (min H_c H_I))

/-- 3.1.4.3: the rows and the columns, each the trials of one experiment. -/
def experiments (M : Matrix A r c) : List (List A) :=
  M.toList.map (·.toList) ++ (List.finRange c).map fun j => M.toList.map (·[j])

def factorial (n : Nat) : Nat := (interval 1 n).prod

def choose (n j : Nat) : Nat := factorial n / (factorial j * factorial (n - j))

section
variable [Zero R] [One R] [Add R] [Sub R] [Mul R] [Pow R Nat] [NatCast R]

/-- 3.1.4.3: `P(X = j)` and `P(X ≥ j)` for the number `X` of successes in `n` trials. -/
def exactly (n : Nat) (p : R) (j : Nat) : R := choose n j * p ^ j * (1 - p) ^ (n - j)

def atLeast (n : Nat) (p : R) (j : Nat) : R := ((interval j n).map (exactly n p)).sum

variable [DecidableEq A] [LT R] [LE R] [DecidableLE R]

/-- 3.1.4.3. -/
def X_max (M : Matrix A r c) : Nat :=
  -- 2., 3., 4.
  ((experiments M).flatMap fun trials => trials.eraseDups.map (trials.count ·)).foldr max 0

/-- 3.1.4.3, with `p = 2^(-H_I)`. -/
def SanityCheck.Fails [Div R] (p : R) (M : Matrix A 1000 1000) : Prop :=
  -- 1., 5.
  atLeast 1000 p (X_max M) < (5 : Nat) / (1000000 : Nat)

/-- 4.4.2, footnote 10: the least `k` with `P(X ≤ k) ≥ criterion`, and `n + 1` if there is none. -/
def CRITBINOM (n : Nat) (p criterion : R) : Nat :=
  (((interval 0 n).map (exactly n p)).scanl (· + ·) 0).tail.findIdx (criterion ≤ ·)

end

/-! ## 3.1.5 Conditioning components, and Appendices E and F -/

/-- 3.1.5 and 3.1.6: `w` samples, followed by the outputs of additional noise sources. -/
def conditionerInput {w : Nat} (primary : Vector (Vector Bool n) w) (additional : Bits := []) : Bits :=
  bitstring primary.toList ++ additional

def n_in (w n : Nat) : Nat := w * n

def h_in [Mul R] [NatCast R] (w : Nat) (h : R) : R := w * h

/-- F: the value on a string of `w + 1` blocks comes from the value on the first `w` and the last block. -/
def CBC_MAC (E : Vector Bool n → Vector Bool n) : (w : Nat) → Vector Bool (n * w) → Vector Bool n
  -- 2.
  | 0, _ => zeros n
  -- 1., 3., 4.
  | w + 1, X => E (CBC_MAC E w (MSB (n * w) X (by simp [Nat.mul_succ])) ^^^ LSB n X (by simp [Nat.mul_succ]))

/-- 3.1.5.1.1: AES with each size of key. -/
inductive Aes | AES_128 | AES_192 | AES_256

def Aes.keySize : Aes → Nat
  | AES_128 => 128
  | AES_192 => 192
  | AES_256 => 256

def Aes.E : (a : Aes) → Vector Bool a.keySize → Vector Bool 128 → Vector Bool 128
  | AES_128 => Sp80090a.AES Fips197.AES_128
  | AES_192 => Sp80090a.AES Fips197.AES_192
  | AES_256 => Sp80090a.AES Fips197.AES_256

def Aes.blockCipher (a : Aes) : Sp80090a.BlockCipher := ⟨128, a.keySize, a.E, by cases a <;> decide⟩

/-- 3.1.5.1.1: an approved hash function, and the order in which HMAC writes the bits of its constants. -/
structure HashFunction extends Sp80090a.ApprovedHash where
  order : Fips198.BitOrder := bitsMsb

/-- 3.1.5.1.1: FIPS 202 takes a string bit by bit, or byte by byte through its B.1, where the least significant bit
of a byte stands first. -/
inductive Reading | bitwise | bytewise

/-- Each group of eight bits reversed, and so the shorter group at the end. -/
def regroup (X : Vector Bool n) : Vector Bool n :=
  .ofFn fun i => X[min n (8 * (i.val / 8) + 8) - 1 - i.val % 8]

def sha3 (B L seedlen : Nat) (H : Bits → Vector Bool (8 * L)) (reading : Reading)
    (column : (8 * L, seedlen) ∈ [(160, 440), (224, 440), (256, 440), (384, 888), (512, 888)] ∧ 64 ≤ B := by decide) :
    HashFunction :=
  match reading with
  | .bitwise => ⟨⟨B, L, seedlen, fun M _ => H M, column⟩, bitsLsb⟩
  | .bytewise => ⟨⟨B, L, seedlen, fun M _ => regroup (H (regroup (first M.length M))), column⟩, bitsMsb⟩

def approved (reading : Reading) : List HashFunction :=
  [Sp80090a.SHA1, Sp80090a.SHA224, Sp80090a.SHA256, Sp80090a.SHA384, Sp80090a.SHA512, Sp80090a.SHA512_224,
    Sp80090a.SHA512_256].map ({toApprovedHash := ·}) ++
  [sha3 144 28 440 Fips202.SHA3_224 reading, sha3 136 32 440 Fips202.SHA3_256 reading,
    sha3 104 48 888 Fips202.SHA3_384 reading, sha3 72 64 888 Fips202.SHA3_512 reading]

/-- 3.1.5.1.1: a vetted component, with its key if it has one. -/
inductive Vetted
  | HMAC (H : HashFunction) (Key : Bits)
  | CMAC (a : Aes) (Key : Vector Bool a.keySize)
  | CBC_MAC (a : Aes) (Key : Vector Bool a.keySize)
  | Hash (H : HashFunction)
  | Hash_df (H : HashFunction)
  | Block_Cipher_df (a : Aes)

/-- Table 1. -/
def Vetted.n_out : Vetted → Nat
  | HMAC H _ | Hash H | Hash_df H => H.outlen
  | CMAC .. | CBC_MAC .. => 128
  | Block_Cipher_df a => a.keySize

def Vetted.nw : Vetted → Nat
  | HMAC H _ | Hash H | Hash_df H => H.outlen
  | CMAC .. | CBC_MAC .. => 128
  | Block_Cipher_df a => a.keySize

/-- 3.1.5.1.1: the lengths of input that each function takes in its own document. -/
def Vetted.Takes (length : Nat) : Vetted → Prop
  | HMAC H Key => len(Key) < 2 ^ H.B ∧ 8 * H.B + length < 2 ^ H.B
  | CMAC .. => True
  | CBC_MAC .. => 128 ∣ length
  | Hash H => length < 2 ^ H.B
  | Hash_df H => 40 + length < 2 ^ H.B
  | Block_Cipher_df _ => 8 ∣ length ∧ length < 2 ^ 35

/-- 3.1.5.1.1. -/
def Vetted.condition : (f : Vetted) → (X : Bits) → f.Takes len(X) → Vector Bool f.n_out
  | HMAC H Key, X, h =>
    have := H.sizes; have := h.1; have := h.2
    Fips198.HMAC H.order (@H.Hash) Key X (by omega) (by omega)
  | CMAC a Key, X, _ => Sp80038b.CMAC (a.E Key) X 128
  | CBC_MAC a Key, X, _ => Sp80090bSecond.CBC_MAC (a.E Key) (len(X) / 128) (first _ X (Nat.mul_div_le ..))
  | Hash H, X, h => H.Hash X h
  | Hash_df H, X, h => Sp80090a.Hash_df H.toApprovedHash X H.outlen ⟨h, by omega⟩
  | Block_Cipher_df a, X, h =>
    have := h.1; have := h.2
    (Sp80090a.Block_Cipher_df a.blockCipher X a.keySize ⟨by omega, by omega, by cases a <;> decide⟩).get (by
      unfold Sp80090a.Block_Cipher_df; dsimp only; split
      · cases a <;> simp [Aes.keySize] at *
      · rfl)

/-- 3.1.5.1.2: an output cut to `m` bits, and the entropy that is left. -/
def Vetted.truncated (f : Vetted) (X : Bits) (m : Nat) (h : f.Takes len(X) ∧ m ≤ f.n_out) : Vector Bool m :=
  MSB m (f.condition X h.1)

def truncatedEntropy [Mul R] [Div R] [NatCast R] (h_out : R) (n_out m : Nat) : R := m / n_out * h_out

/-- 3.1.5.2, given the value of `Output_Entropy`. -/
def nonVettedEntropy [Min R] [Mul R] [Div R] [NatCast R] (output_entropy : R) (n_out : Nat) (h' : R) : R :=
  min output_entropy (min ((999 : Nat) / (1000 : Nat) * n_out) (h' * n_out))

/-- E: the example. -/
def Example.h₁ (X : Bits) (h : len(X) < 2 ^ 64 := by bound) : Vector Bool 64 :=
  -- 1.
  MSB 64 (Fips180.SHA256 X)

/-- E. -/
def Example.F (X : Bits) (h : len(X) < 2 ^ 64 := by bound) : Vector Bool 128 :=
  -- 2.
  MSB 128 (Fips180.SHA256 (h₁ X ++ h₁ X) (by simp))

/-- B: the example under "Narrowest internal width". -/
def Example.f (x : Vector Bool 1000) : Vector Bool 162 := Fips180.SHA1 x ++ (#v[0, 1] : Vector Bool 2)

/-! ## 4 Health tests

`Signals s t` says that the test signals a failure when it has read sample `t`. -/

/-- 4.4.1: the cutoff for `α = 2^(-a)`. -/
def RepetitionCount.cutoff (a H : Rat) (_h : 0 < H := by bound) : Int := 1 + (a / H).ceil

/-- 4.4.1: the samples from an earlier one up to sample `t` are equal, and they are `C` or more. -/
def RepetitionCount.Signals (C : Nat) (s : Samples A) (t : Nat) : Prop :=
  -- 1., 2., 3., 4., 5.
  ∃ start < t, start + C ≤ t + 1 ∧ ∀ i < t, start ≤ i → s i = s t

/-- 4.4.2: the window size for an alphabet of `k` symbols. -/
def windowSize (k : Nat) (_h : 2 ≤ k := by bound) : Nat := if k = 2 then 1024 else 512

namespace AdaptiveProportion
variable [DecidableEq A] (W C : Nat) (s : Samples A)

/-- 4.4.2: `B` after pass `i` of step 3 in window `m`, which begins with sample `W * m`. -/
def B (m i : Nat) : Nat :=
  -- 1., 2., 3., 4.
  (interval 0 i).countP fun j => s (W * m + j) = s (W * m)

/-- 4.4.2, with the comparison in every pass of step 3. -/
def Signals (t : Nat) : Prop := t % W ≠ 0 ∧ C ≤ B W s (t / W) (t % W)

/-- 4.4.2, with the comparison only in a pass that increases `B`. -/
def SignalsOnMatch (t : Nat) : Prop := Signals W C s t ∧ s t = s (W * (t / W))

/-- 4.4.2, with the comparison after the loop. -/
def WindowFails (m : Nat) : Prop := C ≤ B W s m (W - 1)

/-- 4.4.2, as in the prose: the count leaves out the first sample of the window. -/
def WindowFailsInProse (m : Nat) : Prop := C ≤ (interval 1 (W - 1)).countP fun j => s (W * m + j) = s (W * m)

/-- 4.4.2: the extension for binary sources, with `B` at the end of the window. -/
def WindowFailsExtended (m : Nat) : Prop := WindowFails W C s m ∨ C ≤ W - B W s m (W - 1)

end AdaptiveProportion

/-- 4.4.2, footnote 10, with `p = 2^(-H)`. -/
def AdaptiveProportion.cutoff [Zero R] [One R] [Add R] [Sub R] [Mul R] [Pow R Nat] [NatCast R] [LE R] [DecidableLE R]
    (W : Nat) (p α : R) : Nat :=
  1 + CRITBINOM W p (1 - α)

/-- Table 2: `W`, the entropy and `C`. -/
def Table2 : List (Nat × Rat × Nat) := [
  (1024, 0.2, 941), (1024, 0.4, 840), (1024, 0.6, 748), (1024, 0.8, 664), (1024, 1, 589),
  (512, 0.5, 410), (512, 1, 311), (512, 2, 177), (512, 4, 62), (512, 8, 13)]

/-- 4.4: the cutoffs and the window size of the two approved tests. -/
structure Cutoffs where
  (repetition W proportion : Nat)

/-- 4.3, item 1a: neither test signals on the first `L` samples. -/
def Cutoffs.Pass [DecidableEq A] (P : Cutoffs) (s : Samples A) (L : Nat) : Prop :=
  ∀ t < L, ¬RepetitionCount.Signals P.repetition s t ∧ ¬AdaptiveProportion.Signals P.W P.proportion s t

/-- 4.3, items 4 and 5. -/
def Cutoffs.PassStartUp [DecidableEq A] (P : Cutoffs) (s : Samples A) (L : Nat) : Prop := 1024 ≤ L ∧ P.Pass s L

/-- 4.3, item 3. -/
def Recommended (α : Rat) : Prop := 1 / 2 ^ 40 ≤ α ∧ α ≤ 1 / 2 ^ 20

/-- 4.5, criterion a: the number of consecutive appearances that has to be exceeded. -/
def stuckLength (H : Rat) (_h : 0 < H := by bound) : Int := (100 / H).ceil

/-! ## 6.4 Reducing the symbol space -/

/-- 6.4: `place[i]` is the position of the bit with rank `i`. Each position occurs, and no bit is assumed to contribute
more than one before it. -/
def IsRanking [LE R] (contribution : Vector R n) (place : Vector (Fin n) n) : Prop :=
  -- 1., 2a., 2b., 2c.
  (∀ a : Fin n, a ∈ place) ∧ ∀ i j : Fin n, i ≤ j → contribution[place[j]] ≤ contribution[place[i]]

def reduce (place : Vector (Fin n) n) (m : Nat) (X : Vector Bool n) (h : m ≤ n := by bound) : Vector Bool m :=
  .ofFn fun i => X[place[i.val]]

end Standards.Sp80090bSecond
