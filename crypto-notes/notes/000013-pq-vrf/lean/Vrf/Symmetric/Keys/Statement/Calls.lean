import Vrf.Symmetric.Keys.Statement.Stages
/-! # Commitments by an ideal primitive

Rows (a) to (d) on ambiguous commitments in designs/d-symmetric/proofs.md, section 2, and the binding claims of its section 4. The
primitive is a draw of `μ` and its calls count. Side oracles read an independent draw of `τ`, and their calls are free. -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Fintype
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {U Ω Z C : Type} {V : Z → Type}

/-- An output names `m` commitments, and one is ambiguous (`amb`) with chance at most `W ε`, where `W` includes `n` calls for each
commitment. The bound comes from a planting of load `s w` on the primitive alone, which may join others. -/
def Hard (μ : PMF U) (t : U → Table V) (τ : PMF Ω) (amb : U → Ω → C → Prop) (n : ℕ) (s : Ω → ℝ≥0∞) (ε : ℝ) : Prop :=
  ∀ (Z' α : Type) (V' : Z' → Type) (tab : Ω → Table V') (names : Ω → α → Finset C) (m : ℕ), (∀ w y, (names w y).card ≤ m) →
    let win (u : U × Ω) (y : α) := ∃ c ∈ names u.2 y, amb u.1 u.2 c
    (∀ p j q d h, Counted all Sum.isLeft j q d h p →
      wins (pair μ τ) (tabs t tab) p win ≤ work (j * q) d (h + n * m : ℕ) * ε) ∧
    mean τ s ≤ .ofReal ε ∧ ∃ P : Planting (U × Ω) α, P.Covers (pair μ τ) win ∧ (∀ u z, P.load (tabs t tab) u (.inl z) ≤ s u.2) ∧
      (∀ u z, P.load (tabs t tab) u (.inr z) = 0) ∧ mean (pair μ τ) (fun u => ⨆ y, P.heap u y) ≤ .ofReal (n * m * ε)
/-- The load is the same at each draw. -/
abbrev Even (μ : PMF U) (t : U → Table V) (τ : PMF Ω) (amb : U → Ω → C → Prop) (n : ℕ) (ε : ℝ) := Hard μ t τ amb n (fun _ => .ofReal ε) ε
/-- A classical owner makes `h < H` calls of the primitive and names one commitment. No call for a verifier is added. -/
def HardClassical (μ : PMF U) (t : U → Table V) (τ : PMF Ω) (amb : U → Ω → C → Prop) (H : ℕ) (bound : ℝ → ℝ) : Prop :=
  ∀ (Z' α : Type) (V' : Z' → Type) (tab : Ω → Table V') (name : Ω → α → C) p (h : ℕ), h < H → Law.Calls Sum.isLeft p h →
    wins (pair μ τ) (tabs t tab) p (fun u y => amb u.1 u.2 (name u.2 y)) ≤ bound h
abbrev ciphers (κ X : Type) [Fintype κ] [Fintype X] : PMF (κ → Equiv.Perm X) := unif _

/-! ## Two blocks under the key -/
/-- **Row (a).** The cipher key is the seed `k` with a public part `t p`, and at most `r` positions with one public part use a
block: `r = 1` for disjoint pairs and `r = 2` for pairs that overlap. -/
def RowA : Prop := ∀ (Ω K T κ X Pos : Type) [Fintype K] [Fintype κ] [Fintype X] [Fintype Pos] (τ : PMF Ω) (key : T × K ↪ κ)
  (t : Pos → T) (z z' : Pos → X) (r : ℕ), card K ≤ card X → card Pos ≤ card X ^ 2 → (∀ p, z p ≠ z' p) → 1 ≤ r →
  (∀ a x, {p | t p = a ∧ (z p = x ∨ z' p = x)}.ncard ≤ r) →
  Even (ciphers κ X) cipher τ (fun E _ (c : Pos × X × X) =>
    Twice fun k => E (key (t c.1, k)) (z c.1) = c.2.1 ∧ E (key (t c.1, k)) (z' c.1) = c.2.2) 3 (r / card X)
/-- The public key of the AES-sum VRF has two keys. The block `c w s` is the hash of the seed, or any other function. -/
def sumKey {S : Type} (c : Ω → S → Bits 128) (E : Bits 128 → Equiv.Perm (Bits 128)) (w : Ω) (pk : S × Bits 128 × Bits 128) : Prop :=
  Twice fun k => E k (c w pk.1) = pk.2.1 ∧ E k (c w pk.1 + Pi.single 0 1) = pk.2.2
def SumKey : Prop := ∀ (Ω S : Type) (τ : PMF Ω) (c : Ω → S → Bits 128),
  Even (ciphers _ _) cipher τ (sumKey c) 3 (1 / 2 ^ 128) ∧
  HardClassical (ciphers _ _) cipher τ (sumKey c) (2 ^ 128 - 1) fun h => (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2

/-! ## A hash of the seed -/
/-- **Row (b).** The output opens the seed `c.2` at the position `c.1`, and another seed has its hash. -/
def RowB : Prop := ∀ (Ω K Y Pos : Type) [Fintype K] [Fintype Y] [Nonempty Y] [Fintype Pos] (τ : PMF Ω),
  let amb (H : Pos × K → Y) (_ : Ω) (c : Pos × K) := ∃ k, k ≠ c.2 ∧ H (c.1, k) = H c
  Even (V := fun _ => Y) (unif _) id τ amb 2 (card K / (2 * card Y)) ∧
  (card K = 2 ^ 128 → card Y = 2 ^ 256 → Even (V := fun _ => Y) (unif _) id τ amb 2 (1 / 2 ^ 129))

/-! ## Keyed calls -/
/-- For each seed and each `i : I`, one call with the key added on both sides. -/
structure Calls (Ω κ X : Type) [AddCommGroup X] where
  (S K I : Type) [finS : Fintype S] [finK : Fintype K] [grp : AddCommGroup K] [finI : Fintype I] [neI : Nonempty I]
  (a : Ω → S → I → κ) (b : Ω → S → I → X) (inp out : K →+ X) (inp_inj : Function.Injective inp) (out_inj : Function.Injective out)
attribute [instance] Calls.finS Calls.finK Calls.grp Calls.finI Calls.neI
namespace Calls
variable {κ X : Type} [AddCommGroup X] [Fintype κ] [Fintype X] (M : Calls Ω κ X)
def val (E : κ → Equiv.Perm X) (w : Ω) (s : M.S) (k : M.K) : M.I → X := fun i => E (M.a w s i) (M.inp k + M.b w s i) + M.out k
/-- Two keys give the commitment, at a seed whose calls have different cipher keys. -/
def amb (E : κ → Equiv.Perm X) (w : Ω) (c : M.S × (M.I → X)) : Prop :=
  (M.a w c.1).Injective ∧ Twice (M.val E w c.1 · = c.2)
/-- The largest number of calls that can have one cipher key and input. -/
def crowd (w : Ω) : ℝ≥0∞ := ⨆ x : κ × X, ({c : M.S × M.I | M.a w c.1 c.2 = x.1 ∧ ∃ k, M.inp k + M.b w c.1 c.2 = x.2}.ncard : ℝ≥0∞)
def weight : ℝ := (card M.K - 1) / (card X - 1) ^ card M.I
end Calls
/-- The common form of rows (c) and (d). The premise on sizes makes five keys for one commitment rare. -/
def KeyedCalls : Prop := ∀ (Ω κ X : Type) [AddCommGroup X] [Fintype κ] [Fintype X] (M : Calls Ω κ X) (τ : PMF Ω) (μ : ℝ), 1 ≤ μ →
  mean τ M.crowd ≤ .ofReal μ →
  card M.K * card M.S * (card M.K).choose 5 * card X ^ card M.I ≤ (card X).descFactorial 5 ^ card M.I →
  Hard (ciphers κ X) cipher τ M.amb 3 (fun w => M.crowd w * .ofReal M.weight) (μ * M.weight)
/-- For classical owners, with one call and with two. -/
def KeyedClassical : Prop := ∀ (Ω κ X : Type) [AddCommGroup X] [Fintype κ] [Fintype X] (M : Calls Ω κ X) (τ : PMF Ω),
  (card M.I = 1 → HardClassical (ciphers κ X) cipher τ M.amb (card X) fun h => (h * (h - 1) / 2 + card M.K) / (card X - h)) ∧
  (card M.I = 2 → ∀ μ : ℝ, 0 ≤ μ → mean τ M.crowd ≤ .ofReal μ → HardClassical (ciphers κ X) cipher τ M.amb (card X - 1) fun h =>
    (μ * (h * (h - 1) / 2) + h ^ 2 / 4 + card M.K) / (card X - h - 1) ^ 2)
/-- The key of the AES mode has two openings: `a i` and `b i` are the cipher key and the offset of call `i`. -/
def modeKey (E : Bits 128 → Equiv.Perm (Bits 128)) (a b y : Fin 2 → Bits 128) : Prop := Twice fun k => ∀ i, E (a i) (k + b i) + k = y i
/-- **Row (c):** the cipher keys are seed‖0 and seed‖1, and the offsets are any functions. -/
def RowC : Prop := ∀ (Ω : Type) (τ : PMF Ω) (b : Ω → Bits 127 → Fin 2 → Bits 128),
  let amb E w (c : Bits 127 × (Fin 2 → Bits 128)) := modeKey E (fun i => Fin.snoc (α := fun _ => F2) c.1 (i : F2)) (b w c.1) c.2
  Even (ciphers _ _) cipher τ amb 3 (1 / (2 ^ 128 - 1)) ∧
  HardClassical (ciphers _ _) cipher τ amb (2 ^ 128 - 1) fun h => (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2
section
variable (key : (Bits 128 → Equiv.Perm (Bits 128)) → (a b y : Fin 2 → Bits 128) → Prop)
/-- The cipher keys and offsets are hashes of (seed, i). The owner names a seed and two blocks that `key` finds ambiguous. -/
def hashedWins {Z' : Type} {V' : Z' → Type} (τ : PMF Ω) (tab : Ω → Table V') := fun p : Prog _ _ (Bits 128 × (Fin 2 → Bits 128)) =>
  wins (pair (ciphers _ _) (pair (unif (Bits 128 × Fin 2 → Bits 128 × Bits 128)) τ))
    (tabs cipher (tabs (V := fun _ => Bits 128 × Bits 128) id tab)) p
    fun u c => key u.1 (fun i => (u.2.1 (c.1, i)).1) (fun i => (u.2.1 (c.1, i)).2) c.2
/-- Calls of the cipher and of the hash count, and `W` includes four more. -/
def HashedHard (ε : ℝ) : Prop := ∀ (Ω Z' : Type) (V' : Z' → Type) (τ : PMF Ω) (tab : Ω → Table V') p j q d h,
  Counted all (Sum.elim all Sum.isLeft) j q d h p → hashedWins key τ tab p ≤ work (j * q) d (h + 4 : ℕ) * ε
def HashedClassical (H : ℕ) (bound : ℝ → ℝ) : Prop := ∀ (Ω Z' : Type) (V' : Z' → Type) (τ : PMF Ω) (tab : Ω → Table V') p (h : ℕ),
  h < H → Law.Calls (Sum.elim all Sum.isLeft) p h → hashedWins key τ tab p ≤ bound h
end
/-- The AES mode as lean.py has it. The last term of the classical bound is the chance of naming a seed whose two cipher keys
are equal. -/
def ModeHashed : Prop := HashedHard modeKey (44 / (2 ^ 128 - 1)) ∧
  HashedClassical modeKey (2 ^ 128 - 1) fun h => (22 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 + (h + 1) / 2 ^ 128
/-- The public key of Ascon's 128-bit form has two keys, with the permutation `P ()` in the place of Ascon's. -/
def asconKey (P : Unit → Equiv.Perm (Ascon.State F2)) (h y : Ascon.State F2) : Prop :=
  Twice fun k => P () (h + Ascon.put 1 k) + Ascon.lin (Ascon.put 3 k) = y
/-- **Row (d),** where the side draw holds the hash of the seeds, and the classical bound of section 4 at any point `h`. -/
def RowD : Prop := ∀ (Ω : Type) (τ : PMF Ω),
  (∃ s, Hard (ciphers _ _) (V := fun _ => Ascon.State F2) (fun P => both (P ())) (pair (unif (Bits 128 → Ascon.State F2)) τ)
    (fun P w (c : Bits 128 × Ascon.State F2) => asconKey P (w.1 c.1) c.2) 3 s (1 / 2 ^ 190)) ∧
  HardClassical (ciphers _ _) (V := fun _ => Ascon.State F2) (fun P => both (P ())) τ
    (fun P _ (c : Ascon.State F2 × Ascon.State F2) => asconKey P c.1 c.2) (2 ^ 320) fun h => (h ^ 2 / 2 + 2 ^ 128) / (2 ^ 320 - h)
end Vrf.Symmetric.Keys
