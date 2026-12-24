import SatTimeSpace.Background.Nondeterminism
import SatTimeSpace.Slowdown.Hypothesis
/-!
# Hidden inputs, segments and intervals

The input X has 2^x bits. Each is hidden in a block of 2^u positions, and position j of block i is
number i 2^u + j. A segment has 2^r steps, so r is the logarithm of the paper's r. Blocks are a
constant factor longer than segments, u = r + 5, because the family of functions h is not quite
S-wise independent.
-/
namespace SatTimeSpace.Hiding

/-! ## Hiding -/

/-- OR(Z): bit i is the OR of block i. -/
def orBlocks (x u : ℕ) (Z : BitArray) : BitArray :=
  ⟨x, fun i => decide (i < 2 ^ x ∧ ∃ k < 2 ^ u, Z.bit (i * 2 ^ u + k) = true),
    fun i hi => by simp [hi.not_gt]⟩

/-- h(i): the leading u bits of the value at i, modulo 2^(B + u), of the polynomial whose
coefficients are listed in `h`. Below, B is S x. -/
def hiddenPosition (h : List ℕ) (B u i : ℕ) : ℕ :=
  h.foldr (fun a acc => (a + i * acc) % 2 ^ (B + u)) 0 / 2 ^ B

/-- The position `p` is in Γ_h, the graph of h. -/
def isHidden (h : List ℕ) (B u x p : ℕ) : Bool :=
  decide (p / 2 ^ u < 2 ^ x ∧ p % 2 ^ u = hiddenPosition h B u (p / 2 ^ u))

theorem hidden_lt {h : List ℕ} {B u x q : ℕ} (hq : isHidden h B u x q = true) :
    q / 2 ^ u < 2 ^ x := (of_decide_eq_true hq).1

/-- Z_h(X): the bits of X at the hidden positions, and zeros elsewhere. -/
def hide (h : List ℕ) (B u x : ℕ) (X : ℕ → Bool) : BitArray :=
  ⟨x + u, fun q => isHidden h B u x q && X (q / 2 ^ u), fun q hq => by
    cases hidden : isHidden h B u x q
    · rfl
    · have := hidden_lt hidden
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add] at this
      omega⟩

/-! ## Segments -/

/-- One step on Z_h(X), which also lists the blocks whose hidden bit has been read. Nothing changes
once the list has `S` entries. -/
def countingStep {σ : Type} (addr : σ → ℕ) (step : σ → Bool → σ) (hidden : ℕ → Bool)
    (u S : ℕ) (X : ℕ → Bool) (z : σ × List ℕ) : σ × List ℕ :=
  if S ≤ z.2.length then z
  else if hidden (addr z.1) = true then
    (step z.1 (X (addr z.1 / 2 ^ u)),
      if addr z.1 / 2 ^ u ∈ z.2 then z.2 else (addr z.1 / 2 ^ u) :: z.2)
  else (step z.1 false, z.2)

/-- `T` such steps. If they read `S` hidden bits, a flag is set and stays set. It is the paper's
⊥. -/
def runOrAbandon {σ : Type} (f : σ × List ℕ → σ × List ℕ) (T S : ℕ) (C : σ × Bool) : σ × Bool :=
  ((f^[T] (C.1, [])).1, C.2 || decide (S ≤ (f^[T] (C.1, [])).2.length))

section
variable {α : Type} [Enc α] (M : Machine α) (x r : α → ℕ)

/-- The paper's S. The machine has at most 2^S configurations, h has S coefficients, and a segment
is abandoned when it reads S hidden bits. -/
def readLimit (p : α) : ℕ := 2 * M.size p + 9

/-- A bound on the size of the description of h. -/
def descriptionSize (p : α) : ℕ := readLimit M p * (2 * (readLimit M p * x p + (r p + 5)) + 1)

/-- A step of `M` on Z_h(X). The parameter `p` is that of the machine together with h. -/
def hiddenStep (p : α × List ℕ) (X : ℕ → Bool) : Tree × List ℕ → Tree × List ℕ :=
  countingStep (M.addr p.1) (M.step p.1)
    (isHidden p.2 (readLimit M p.1 * x p.1) (r p.1 + 5) (x p.1)) (r p.1 + 5) (readLimit M p.1) X

/-- Definition 8.2: the map seg_{h,X}. -/
def segment (p : α × List ℕ) (X : ℕ → Bool) : Tree × Bool → Tree × Bool :=
  runOrAbandon (hiddenStep M x r p X) (2 ^ r p.1) (readLimit M p.1)

/-- The configuration is accepting, and the run has not been abandoned. -/
def Accepting (p : α) (C : Tree × Bool) : Prop := M.ans p C.1 = true ∧ C.2 = false

/-- For every h, the machine accepts Z_h(X) if and only if `P` holds. -/
def DecidesOnEveryEncoding (p : α) (X : BitArray) (P : Prop) : Prop :=
  ∀ (h : List ℕ) (T : ℕ), 2 ^ M.clock p ≤ T →
    (M.ans p (M.run p (hide h (readLimit M p * x p) (r p + 5) (x p) X.bit).bit T) = true ↔ P)

/-! ## Intervals

The paper's pair (X, Y) is one array, apart from h. Row i holds the configuration C_i and the bit
X_i. -/

abbrev Boundary := (Tree × Bool) × Bool

def boundary (S : ℕ) (Y : BitArray) (i : ℕ) : Boundary := Y.row (S + 4) i

/-- A guessed configuration that is too long is replaced by a fixed one. -/
def cut (S : ℕ) (C : Tree × Bool) : Tree × Bool := if sz C.1 ≤ S then C else (.nil, false)

/-- C_0 is the initial configuration, and the last of the 2^x + 1 configurations is accepting. -/
def Ends (p : α) (Y : BitArray) : Prop :=
  (boundary (M.size p) Y 0).1 = (M.start p, false) ∧
    Accepting M p (boundary (M.size p) Y (2 ^ x p)).1

/-- Row `i` holds the input bit `b`, and a configuration that is not too long. -/
def Copies (S : ℕ) (Y : BitArray) (i : ℕ) (b : Bool) : Prop :=
  (boundary S Y i).2 = b ∧ sz (boundary S Y i).1.1 ≤ S

/-- C_i yields C_{i+1} in 2^k segments. -/
def IntervalCorrect (k : ℕ) (p : α × List ℕ) (Y : BitArray) (i : ℕ) : Prop :=
  (segment M x r p fun j => (boundary (M.size p.1) Y j).2)^[2 ^ k]
    (cut (M.size p.1) (boundary (M.size p.1) Y i).1) = (boundary (M.size p.1) Y (i + 1)).1

end

/-- Let an input of 2^x bits be hidden in a string of at most about 2^(η x) bits, and let `M` run
for the c-th power of that length. Then its run is covered by 2^x intervals of 2^k segments, and
whether an interval is correct is computed in nondeterministic time 2^(n x). -/
def IntervalTime {c : ℚ} (W : Algorithm c) (η n : ℚ) : Prop :=
  ∀ (α : Type) [Enc α] [Data α] (M : Machine α) (g : α → Tree) (x r : α → ℕ),
    PolyTime g → Small x → Small r → (∀ p, (r p : ℚ) ≤ (η - 1) * x p) →
    ((fun p => (M.clock p : ℚ)) ≼ fun p => c * ((x p : ℚ) + (r p + 5))) →
    ∃ k : α → ℕ, (∀ p, M.clock p ≤ r p + (k p + x p)) ∧
      SingleValued W (fun p : α × List ℕ => g p.1) (fun p => IntervalCorrect M x r (k p.1) p)
        (fun p => n * (x p.1 : ℚ))

end SatTimeSpace.Hiding
