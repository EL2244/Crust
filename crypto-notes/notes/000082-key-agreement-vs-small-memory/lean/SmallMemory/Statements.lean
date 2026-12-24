import SmallMemory.Definitions.Parties
import SmallMemory.Definitions.Construction

/-!
# Key agreement from a hash, if the eavesdropper has no room to sort

The results of the paper. Throughout, `n = log N`, so that `polylog N` is `poly(n)`.
-/

noncomputable section
namespace SmallMemory
open Filter Complexity

/-- `N = 2 ^ n`, as a real number. -/
def N (n : ℕ) : ℝ := 2 ^ n

/-- **Theorem 1.1.** Classical parties with time `N polylog N` and `polylog N` bits of memory, who hear each of their
`O(log log N)` messages once, always agree on a key. An eavesdropper who can reread the transcript and makes `poly(N)` quantum
queries, but has only `N ^ (1 - ε)` qubits, cannot distinguish it from a uniform string. The protocol is the construction at
height `⌈log log N⌉`, though the rest of the statement can be read without knowing it. -/
def KeyAgreementFromAHash : Prop :=
  ∃ P : ∀ n, StreamingProtocol (Input n) (Output n),
    (∀ n, (P n).CarriesOut (construction n (Nat.clog 2 n))) ∧
    StreamingProtocol.IsEfficient P ∧
    (∃ c : ℕ, ∀ n, (P n).steps ≤ 2 ^ n * (n ^ c + c)) ∧
    (∀ n, (P n).messages ≤ 2 * Nat.clog 2 n + 2) ∧
    (∀ n, AlwaysAgrees (P n).run) ∧
    ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ n in atTop,
      Secure (P n).run (queries := N n ^ c) (memory := N n ^ (1 - ε)) (N n ^ (-n / 6 : ℝ))

/-! ## The protocol of Section 4 -/

/-- The two keys of Construction 4.2 are always equal. -/
def Agreement : Prop := ∀ n h, AlwaysAgrees (construction n h)

/-- **Costs in level order.** If the height is easy to compute from `n`, and `4 ^ h` is `polylog N`, then parties with `polylog N`
bits of memory carry out the construction in time `N polylog N`, with `2 h + 2` messages. -/
def LevelOrder : Prop :=
  ∀ h : ℕ → ℕ, PolyTime h → Shared.PolyBounded (fun n => 4 ^ h n) →
    ∃ (P : ∀ n, StreamingProtocol (Input n) (Output n)) (c : ℕ), StreamingProtocol.IsEfficient P ∧
      ∀ n, (P n).CarriesOut (construction n (h n)) ∧
        (P n).steps ≤ 2 ^ n * (n ^ c + c) ∧ (P n).messages ≤ 2 * h n + 2

/-- **Costs in depth-first order.** At any height that is easy to compute, parties with `polylog N` bits of memory carry out the
construction in time `4 ^ h N polylog N` and with `O(n 4 ^ h)` messages. -/
def DepthFirstOrder : Prop :=
  ∀ h : ℕ → ℕ, PolyTime h →
    ∃ (P : ∀ n, StreamingProtocol (Input n) (Output n)) (c : ℕ), StreamingProtocol.IsEfficient P ∧
      ∀ n, (P n).CarriesOut (construction n (h n)) ∧
        (P n).steps ≤ 4 ^ h n * 2 ^ n * (n ^ c + c) ∧ (P n).messages ≤ c * (n * 4 ^ h n + 1)

/-- Parties who carry out the construction always agree, and are exactly as secure as it is. So the order of the vertices is
irrelevant to security, and from here on we speak only of the construction. -/
def SameSecurity : Prop :=
  ∀ (n h : ℕ) (P : StreamingProtocol (Input n) (Output n)), P.CarriesOut (construction n h) →
    AlwaysAgrees P.run ∧ ∀ T S δ, Secure P.run T S δ ↔ Secure (construction n h) T S δ

/-- **Theorem 4.3.** Each level multiplies the bound on Eve's queries by `N ^ (ε / 16)`, except for the last `h₀ = O(log (1 / ε))`. -/
def CostsMultiply : Prop :=
  ∀ (ε : ℝ) (n h h₀ : ℕ), 0 < ε → ε ≤ 0.7 → 0.7 ≤ 1.2 ^ h₀ * ε →
    350 + 14 * Real.logb 2 n ≤ ε * n → h₀ ≤ h → h ≤ ε * n / 20 →
    Secure (construction n h) (queries := N n ^ (ε * (h - h₀) / 16)) (memory := N n ^ (1 - ε)) (N n ^ (-n / 6 : ℝ))

/-- **Corollary 4.4.** Three choices of the height: a constant, `log log N`, and the largest that Theorem 4.3 allows. -/
def ThreeHeights : Prop :=
  ∀ (c ε : ℝ) (h₀ : ℕ), 1 ≤ c → 0 < ε → ε ≤ 0.7 → 0.7 ≤ 1.2 ^ h₀ * ε →
    let Withstands (n h : ℕ) (T : ℝ) := Secure (construction n h) T (N n ^ (1 - ε)) (N n ^ (-n / 6 : ℝ))
    (∀ n h : ℕ, h = h₀ + ⌈16 * c / ε⌉₊ → max (20 * h : ℝ) (350 + 14 * Real.logb 2 n) ≤ ε * n → Withstands n h (N n ^ c)) ∧
    (∀ n : ℕ, 16 * c / ε + h₀ ≤ Real.logb 2 n → Withstands n (Nat.clog 2 n) (N n ^ c)) ∧
    ∀ᶠ n : ℕ in atTop, Withstands n ⌊ε * n / 20⌋₊ (N n ^ (ε ^ 2 * n / 320 - ε * (h₀ + 1) / 16))

/-! ## How far the theorem goes (Section 5)

As in the paper, the cost of an attack is its number of queries and the memory that it keeps across them. Time and
temporary space between two queries are not counted. The constants are explicit. -/

/-- A classical eavesdropper is a quantum one with the same queries and memory. -/
def ClassicalIsQuantum : Prop :=
  ∀ (n : ℕ) (View Out : Type) (C : ClassicalEavesdropper (Input n) (Output n) View Out),
    ∃ E : Eavesdropper (Input n) (Output n) View Out,
      E.queries = C.queries ∧ E.memory = C.memory ∧ ∀ H view, E.prob H view (C.run H view) = 1

/-- **Proposition 5.1.** A classical Eve who takes each table in `B` batches always finds the key, and pays a factor of `4 B`
for each level. -/
def Rereading : Prop :=
  ∀ n h B : ℕ, 40 ≤ n → 20 * h ≤ n → 1 ≤ B → B ≤ 2 ^ n →
    ∃ E : ClassicalEavesdropper (Input n) (Output n) (Transcript n h) (Output n),
      E.queries ≤ 2 * n * 2 ^ n * (4 * B) ^ h ∧ E.memory ≤ 30 * (h * n ^ 2 * N n / B + n ^ 3) ∧
      ∀ H, ∀ o ∈ (construction n h H).support, E.run H o.transcript = o.aliceKey

/-- **With room to sort, Eve wins.** At the height of Theorem 1.1, the tables of the leaves alone have at least `N n⁵` bits. A classical
Eve finds the key with `N n⁴` queries and `N n³` bits of memory. With these bounds in Definition 4.1, the advantage is nearly 1. -/
def Sorting : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let h := Nat.clog 2 n
    2 ^ n * n ^ 5 ≤ width n h 0 * size n h 0 * len (Output n) ∧
    (∃ E : ClassicalEavesdropper (Input n) (Output n) (Transcript n h) (Output n),
      E.queries ≤ N n * n ^ 4 ∧ E.memory ≤ N n * n ^ 3 ∧
      ∀ H, ∀ o ∈ (construction n h H).support, E.run H o.transcript = o.aliceKey) ∧
    ¬ Secure (construction n h) (queries := N n * n ^ 4) (memory := N n * n ^ 3) (1 - 1 / N n ^ n)

/-- **Proposition 5.2.** With Grover's algorithm on a whole batch, the factor for each level is only about `√B`. -/
def BatchedGrover : Prop :=
  ∀ n h B : ℕ, 40 ≤ n → 20 * h ≤ n → 1 ≤ B → B ≤ 2 ^ n →
    ∃ E : Eavesdropper (Input n) (Output n) (Transcript n h) (Output n),
      E.queries ≤ n * N n / B * (1650 * n ^ 2 * √B) ^ (h + 1) ∧ E.memory ≤ n ^ 7 * N n / B ∧
      ∀ H, ∀ o ∈ (construction n h H).support, 1 - (2 : ℝ) ^ (-n ^ 2 / 10 : ℝ) ≤ E.prob H o.transcript o.aliceKey

/-- **Sizes** (Section 5.3). The bound of Theorem 4.3 first passes `(4 ^ h N)²`, which is less than the square of the parties'
work, at `N = 2 ^ 1400`. -/
def Sizes : Prop :=
  IsLeast {n : ℕ | ∃ (ε : ℝ) (h h₀ : ℕ), 0 < ε ∧ ε ≤ 0.7 ∧ 0.7 ≤ 1.2 ^ h₀ * ε ∧
    350 + 14 * Real.logb 2 n ≤ ε * n ∧ h₀ ≤ h ∧ h ≤ ε * n / 20 ∧ (4 ^ h * N n) ^ 2 < N n ^ (ε * (h - h₀) / 16)} 1400

end SmallMemory
