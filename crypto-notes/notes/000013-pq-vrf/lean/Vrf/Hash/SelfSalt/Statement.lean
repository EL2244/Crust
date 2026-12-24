import Vrf.Hash.SelfSalt.Statement.Games
import Quantum.Textbook.Statement
/-! # Theorem 4 and section 4 of the proofs of d-hash

q counts the attacker's own calls. The verifier's calls do not count, apart from one for each skipped slot and the
constants 2 and 32. A quantum attacker makes q queries in superposition in d layers, and h classical ones. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum Quantum.Textbook Vrf.Core

/-! ## Histories, under a fixed step f -/
/-- A follower accepts plain proofs just if they are a history, and each accepted run determines a history. -/
def Histories : Prop := ∀ (V : Type) [DecidableEq V] (f : ℕ → V → V → V) i u v,
  (∀ h, follow (M := Id) f i u v (h.map .next) = if History f i u v h then some h else none) ∧
  ∀ run h, follow (M := Id) f i u v run = some h → History f i u v h ∧ h.length = run.length + skips [run]
/-- Histories with no pair that is both forked and confirmed differ only at a slot where all end, and the values of that
slot have one answer. -/
def Forks : Prop := ∀ (V : Type) (f : ℕ → V → V → V) u v (C : Set (List V)), (∀ h ∈ C, History f 0 u v h) →
  let x (h : List V) (s : ℕ) := (u :: v :: h).getD s u
  (∀ g ∈ C, ∀ h ∈ C, ∀ t, t + 1 < g.length → t < h.length →
    f (t + 1) (x g (t + 1)) (x g (t + 2)) = f (t + 1) (x g (t + 1)) (x h (t + 2)) →
    f (t + 2) (x g (t + 2)) (x g (t + 3)) = x g (t + 1) → x g (t + 2) = x h (t + 2)) →
  ∀ t, ((values C (t + 1)).Nonempty → (values C t).Subsingleton) ∧ ∃ a y, ∀ b ∈ values C t, f (t + 1) a b = y
/-- Over n slots a sound set has at most n + 30 values, so the mean is at most 1 + 30/n. -/
def Mean : Prop := ∀ (V : Type) (C : Set (List V)) (n : ℕ), Sound C → ∑ t ∈ Finset.range n, (values C t).encard ≤ n + 30
/-- The proofs of an honest owner for the run that skips k slots before each shown one, from slot i + 1 on. -/
def proofs {V : Type} (x : ℕ → V) : (i : ℕ) → List ℕ → List (Move V)
  | _, [] => []
  | i, 0 :: l => .next (x (i + 2)) :: proofs x (i + 1) l
  | i, (k + 1) :: l => .jump k (x (i + k + 2)) (x (i + k + 3)) :: proofs x (i + k + 2) l
/-- Under every hash, a follower accepts the honest proofs for any pattern of skipped slots, with the owner's values. -/
def Correct : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (Msg : Type) (H : Point w Msg → Node) N ρ y z (l : List ℕ),
  let c : List (Str w) := chain (M := Id) H N ρ y z; let n := l.length + l.sum
  c.length = N + 3 ∧ (n ≤ N + 1 →
    check (M := Id) H ⟨ρ, c.getD 0 0, c.getD 1 0⟩ (proofs (c.getD · 0) 0 l) = some ((c.drop 2).take n))
/-- A proof has 17 bytes, or 34 after a skipped slot, and a key has 50. The points have distinct strings of bytes. -/
def Sizes : Prop := (∀ z : Str 17, (Move.next z).bytes.length = 17) ∧ (∀ k (y z : Str 17), (Move.jump k y z).bytes.length = 34) ∧
  (∀ k : Key 17, k.bytes.length = 50) ∧ ∀ w, Function.Injective (Point.bytes (w := w))

/-! ## Bounds, with M = 256^w values and N calls in all -/
/-- There are 2 · 2^128 · 2^32 · M loads, which is 2^297 at w = 17. -/
def loads (w : ℕ) : ℕ := 2 ^ 161 * 256 ^ w
def heavy (w N : ℕ) : ℝ := loads w * (N.choose 32 * (1 / 256 ^ w) ^ 32)
def heavyQ (w N : ℕ) : ℝ := √(loads w) * (N.choose 32 * √(10 * (1 / 256 ^ w)) ^ 32)
def pairBound (w n : ℕ) : ℝ := 8 * ((n + 2 : ℕ) * (31 / 256 ^ w) + heavy w (n + 2))
def pairBoundQ (w n : ℕ) : ℝ := 8 * ((n + 2 : ℕ) * (√(10 * (31 / 256 ^ w)) + heavyQ w (n + 2))) ^ 2
def forkBound (w n : ℕ) : ℝ := pairBound w n + heavy w (n + 32)
def forkBoundQ (w n : ℕ) : ℝ := pairBoundQ w n + heavyQ w (n + 32) ^ 2
/-- A game keeps the bound b on programs and b' on quantum attackers, with x calls more than the attacker's. -/
def Keeps {I X α : Type} (game : (I → Code X α) → ℝ) (x : ℕ) (b b' : ℕ → ℝ) : Prop :=
  (∀ A q, (∀ i, Calls (A i) q) → game A ≤ b (q + x)) ∧
  ∀ (A : Alg I X Node α) q d h, Queries A q d h → game A.shadow ≤ b' (q + h + x)
/-- The page's figures. Beyond the stated ranges those over 2^128 exceed 1. -/
def Figures : Prop := ∀ n : ℕ,
  (n + 2 ≤ 2 ^ 128 → pairBound 17 n ≤ 249 * (n + 2) / 2 ^ 136 ∧ forkBound 17 n ≤ (n + 2) / 2 ^ 128) ∧
  (n + 32 ≤ 2 ^ 63 → pairBoundQ 17 n ≤ 10 * (n + 2) ^ 2 / 2 ^ 128 ∧ forkBoundQ 17 n ≤ 10 * (n + 2) ^ 2 / 2 ^ 128)
/-- The term for a load of 32 is below 2^-68 N/2^136, and below 2^-75 under the square for quantum queries. -/
def LoadFigures : Prop := loads 17 = 2 ^ 297 ∧ (∀ N ≤ 2 ^ 128, heavy 17 N ≤ N / 2 ^ 68 / 2 ^ 136) ∧ ∀ N ≤ 2 ^ 63, heavyQ 17 N ≤ 1 / 2 ^ 75
/-- **No pair is both forked and confirmed.** Of the game's three calls two count, since the proof fixes F_j(a, b) in advance. -/
def NoPair : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X),
  Keeps (fun A => both e (A ())) 0 (pairBound w) (pairBoundQ w)
/-- **Theorem 4,** for values of any length. -/
def Unique : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) s,
  Keeps (fun A => forks e s (A ())) s (forkBound w) (forkBoundQ w)
/-- **Theorem 4** at 136 bits, for all counts. -/
def Unique17 : Prop := ∀ (X Msg : Type) (e : Point 17 Msg ↪ X) s,
  Keeps (fun A => forks e s (A ())) s (fun n => (n + 2) / 2 ^ 128) fun n => 10 * (n + 2) ^ 2 / 2 ^ 128
/-- **No outsider's value.** The N + 1 hashes of each key count. -/
def Outsiders : Prop := (∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) n N s,
    Keeps (outsider e n N s) (s + n * (N + 1)) (pairBound w) (pairBoundQ w)) ∧
  ∀ (X Msg : Type) (e : Point 17 Msg ↪ X) n N s, Keeps (outsider e n N s) (s + n * (N + 1))
    (fun n => (n + 2) / 2 ^ 128) fun n => 10 * (n + 2) ^ 2 / 2 ^ 128
/-- The same with the attacker's calls alone, and one more. The last term pays for two equal salts. -/
def OutsidersAlone : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) (n N s : ℕ), N + 1 < 2 ^ 32 →
  let salts : ℝ := n * (n - 1) / 2 ^ 129
  Keeps (outsider e n N s) (s + 1) (· / 256 ^ w + salts) fun q => 10 * q ^ 2 / 256 ^ w + salts
/-- **Bias on late inputs,** for a classical owner with q calls before the beacon and q' after it. A message names its account
i, beacon and datum. The terms pay for histories that are not sound, a guess of the beacon, and a new history. -/
def Unbiased : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg D : Type) [Fintype D] (e : Point w Msg ↪ X) (m L s q q' : ℕ)
  (inp : Fin m → Node → D → Msg) want (ε : ℝ) (A : Owner X w m D), L < 2 ^ 32 →
  (∀ i β d i' β' d', inp i β d = inp i' β' d' → i = i' ∧ β = β' ∧ d = d') → Allowed L want ε →
  Calls A.first q → (∀ σ β, Calls (A.rest σ β) q') →
  steers e L inp want s A ≤ ε + forkBound w q + q / 2 ^ 256 + m * (q' + s + 1) / 256 ^ w
end Vrf.Hash.SelfSalt
