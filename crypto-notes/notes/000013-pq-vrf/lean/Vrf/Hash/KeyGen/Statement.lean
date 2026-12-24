import Vrf.Core.Statement.Scheme
import Vrf.Math.Query.Trees
/-! # Key generation bounds the number of outputs (d-hash, Theorem 8)

The bound covers every scheme of Vrf.Core on a random oracle with any domain: all algorithms may draw coins, and the prover
may keep a state. Outputs are those of the first state, so an output that depends on earlier inputs replays them.
The attacker is the program `attacker`. It computes without bound, and its calls are counted. -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Core Vrf.Bounds Function
variable {P α D : Type} {Y : P → Type}

/-- The program, with the table of its own calls. -/
def noted (p : Prog P Y α) : Prog P Y (α × Table P Y) :=
  p.serve (fun x T => (fun y => (y, update T x (some y))) <$> call x) fun _ => none
/-- The program, with the points of the table T answered from it. -/
def helped (T : Table P Y) (p : Prog P Y α) : Prog P Y α := p.via fun x => (T x).elim (call x) pure
/-- The program can return a under the oracle H. -/
def Can (H : Oracle P Y) (p : Prog P Y α) (a : α) : Prop := a ∈ (fixed H p).support
/-- Two points of the table have answers with one digest. -/
def Collides (dig : (x : P) → Y x → D) (T : Table P Y) : Prop :=
  ∃ x x' y y', x ≠ x' ∧ T x = some y ∧ T x' = some y' ∧ dig x y = dig x' y'
/-- At most n calls on each path. -/
abbrev Asks (p : Prog P Y α) (n : ℕ) : Prop := p.Calls (fun _ => true) n

variable (S : Scheme P Y) (x : ℕ → S.In) (a : S.Aux)
/-- The owner's state after it has proved the first i inputs in turn. -/
def replay (pk : S.PK) (k : S.SK) : ℕ → Prog P Y S.SK
  | 0 => pure k
  | i + 1 => do (·.2) <$> S.prove pk (← replay pk k i) (x i) a
/-- Under every oracle and on all coins, each of the first Q inputs in turn has an output and a proof that verifies. -/
def Complete (Q : ℕ) : Prop := ∀ H pk k₀ i k b, i < Q → Can H S.keygen (pk, k₀) → Can H (replay S x a pk k₀ i) k →
  Can H (S.fails true pk (k₀, k) (x i) a) b → ¬ b
/-- If the verifier accepts two outputs for an honestly made key and one input, the queries of its two runs collide. -/
def CollisionBound (dig : (x : P) → Y x → D) : Prop := ∀ H pk k z π π' y y' V V', Can H S.keygen (pk, k) →
  Can H (noted (S.verify pk z π)) (some y, V) → Can H (noted (S.verify pk z π')) (some y', V') → y ≠ y' →
  Collides dig (V.union V')
/-- A candidate: the keys and the table of answers that key generation gives. -/
abbrev Cand := (S.PK × S.SK) × Table P Y
/-- Key generation sees σ bits: its coins and answers lead to one of at most 2^σ candidates, all in C. -/
def Sees (C : Finset (Cand S)) (σ : ℕ) : Prop := (∀ H c, Can H (noted S.keygen) c → c ∈ C) ∧ C.card ≤ 2 ^ σ
/-- Key generation makes K queries, an output or a proof E, and verification v. -/
def Counts (K E v : ℕ) : Prop := Asks S.keygen K ∧ (∀ pk k z, Asks (S.eval pk k z) E) ∧ (∀ pk k z, Asks (S.prove pk k z a) E) ∧
  ∀ pk z π, Asks (S.verify pk z π) v

/-! ## The attacker -/
variable (ν : (x : P) → PMF (Y x)) (M : ℕ) [NeZero M]
/-- The output on input i under a candidate's keys. -/
def guess (c : Cand S) (i : ℕ) : Prog P Y (Option S.Out) := S.eval c.1.1 c.1.2 (x i)
/-- A real run of a candidate drawn by weight: its output and its queries. -/
def trial (w : PMF (Cand S)) (i : ℕ) : Prog P Y (Option S.Out × Table P Y) := do
  let c ← sample w; noted (helped c.2 (guess S x c i))
/-- The answers known after m more real runs. -/
def trials (w : PMF (Cand S)) (i : ℕ) (W : Table P Y) : ℕ → Prog P Y (Table P Y)
  | 0 => pure W
  | m + 1 => do let W ← trials w i W m; (·.2.union W) <$> trial S x w i
/-- From 1 to M real runs: the answers known before the last, and the last. -/
def predict (w : PMF (Cand S)) (i : ℕ) (W : Table P Y) : Prog P Y (Table P Y × Option S.Out × Table P Y) := do
  let m ← sample (unif (Fin M)); let W ← trials S x w i W m; (W, ·) <$> trial S x w i
/-- A candidate drawn by weight, and the output of its simulated run on the known answers W. It costs no query. -/
def simulated (w : PMF (Cand S)) (i : ℕ) (W : Table P Y) : PMF (Cand S × Option S.Out) :=
  w.bind fun c => (lazy ν (guess S x c i) (c.2.union W)).map (c, ·)
/-- Each weight is multiplied by the chance that a simulated run gives y, and the weights are scaled to sum to one. -/
def reweigh (w : PMF (Cand S)) (i : ℕ) (W : Table P Y) (y : Option S.Out) : PMF (Cand S) :=
  (given (simulated S x ν w i W) (·.2 = y)).map (·.1)
variable (shows : S.In → S.In → Prop) (C : Finset (Cand S)) (hC : C.Nonempty)
/-- One honest owner, who is never corrupted. A proof for z opens z and each z' with shows z z'. -/
abbrev owner : System P Y := S.system { n := 1, shows, corrupt := false }
/-- The weights and the known answers after i rounds. -/
def learn (pk : S.PK) : ℕ → Prog (P ⊕ (owner S shows).Ask) (Two Y (owner S shows).Reply) (PMF (Cand S) × Table P Y)
  | 0 => pure (.uniformOfFinset C hC, fun _ => none)
  | i + 1 => do
    let s ← learn pk i
    let r ← left (predict S x M s.1 i s.2)
    let π ← right (call (R := (owner S shows).Reply) (.act (.prove (0 : Fin 1) (x i) a)))
    let v ← left (noted (π.1.elim (pure none) (S.verify pk (x i))))
    pure (reweigh S x ν s.1 i (v.2.union r.1) v.1, r.2.2.union (v.2.union r.1))
/-- **The attacker** stops in a random round among Q, and names the output of that round's last run. -/
def attacker (Q : ℕ) [NeZero Q] : (owner S shows).Player (List ((Fin 1 × S.In) × S.Out)) := fun pk => do
  let i ← sample (unif (Fin Q))
  let s ← learn S x a ν M shows C hC (pk 0) i
  let r ← left (predict S x M s.1 i s.2)
  pure (r.2.1.toList.map ((0, x i), ·))

/-! ## Claims -/
/-- The class: all premises on a scheme, on Q inputs of which none opens a later one, and on the oracle's answers. -/
structure InClass (dig : (x : P) → Y x → D) (β : ℝ) (Q K E v σ : ℕ) : Prop where
  (complete : Complete S x a Q) (bound : CollisionBound S dig) (sees : Sees S C σ) (counts : Counts S a K E v)
  (fresh : ∀ j i, j < i → i < Q → x j ≠ x i ∧ ¬ shows (x j) (x i))
  (spread : ∀ z z' y', z ≠ z' → mass (ν z) {y | dig z y = dig z' y'} ≤ β) (nonneg : 0 ≤ β)
/-- All queries of the experiment, with those of one simulated owner and verifier. -/
def total (Q K E v M : ℕ) : ℕ := K + (Q + 1) * ((M + 2) * E + v)
/-- The chance that the attacker names the output of an input that no proof has opened. -/
def success (Q : ℕ) [NeZero Q] : ℝ :=
  (owner S shows).chance (.random ν) ((owner S shows).predicts 1) (attacker S x a ν M shows C hC Q)

/-- **Theorem 8 with free parameters.** -/
def General : Prop := ∀ {P D : Type} {Y : P → Type} (S : Scheme P Y) x a ν (M : ℕ) [NeZero M] shows C hC
  (dig : (x : P) → Y x → D) (β : ℝ) (Q K E v σ : ℕ) [NeZero Q], InClass S x a ν shows C dig β Q K E v σ →
  1 - σ * Real.log 2 / Q - (K + Q * E) / M - 3 * total Q K E v M ^ 2 * β ≤ success S x a ν M shows C hC Q
/-- **The attacker's calls:** Q (M E + v) queries, and fewer than Q requests. -/
def Cost : Prop := ∀ {P : Type} {Y : P → Type} (S : Scheme P Y) x a ν (M : ℕ) [NeZero M] shows C hC
  (Q K E v : ℕ) [NeZero Q], Counts S a K E v → ∀ pk,
  (attacker S x a ν M shows C hC Q pk).Calls Sum.isLeft (Q * (M * E + v)) ∧
  (attacker S x a ν M shows C hC Q pk).Calls Sum.isRight (Q - 1)
/-- **Theorem 8:** Q = 2σ and M = 10 (K + Q E). -/
def Claim : Prop := ∀ {P D : Type} {Y : P → Type} (S : Scheme P Y) x a ν shows C hC
  (dig : (x : P) → Y x → D) (β : ℝ) (K E v σ : ℕ) [NeZero (2 * σ)] [NeZero (10 * (K + 2 * σ * E))],
  InClass S x a ν shows C dig β (2 * σ) K E v σ →
  0.55 - 3 * total (2 * σ) K E v (10 * (K + 2 * σ * E)) ^ 2 * β ≤
    success S x a ν (10 * (K + 2 * σ * E)) shows C hC (2 * σ)
/-- **With 256-bit digests:** for at most 2^30 bits seen and at most 2^22 queries in each algorithm, as in a table of 2^20 slots
whose prover keeps only the seed, fewer than 2^31 proofs and 2^110 queries predict an output with chance 0.55. -/
def Figures : Prop := ∀ {P D : Type} {Y : P → Type} (S : Scheme P Y) x a ν shows C hC (dig : (x : P) → Y x → D),
  InClass S x a ν shows C dig (1 / 2 ^ 256) (2 ^ 31) (2 ^ 22) (2 ^ 22) (2 ^ 22) (2 ^ 30) →
  0.55 ≤ success S x a ν (10 * (2 ^ 22 + 2 ^ 31 * 2 ^ 22)) shows C hC (2 ^ 31) ∧ ∀ pk,
    (attacker S x a ν (10 * (2 ^ 22 + 2 ^ 31 * 2 ^ 22)) shows C hC (2 ^ 31) pk).Calls Sum.isLeft (2 ^ 110) ∧
    (attacker S x a ν (10 * (2 ^ 22 + 2 ^ 31 * 2 ^ 22)) shows C hC (2 ^ 31) pk).Calls Sum.isRight (2 ^ 31 - 1)
/-- **Bits against hashes:** a key generation that draws from at most 2^s coins and then makes K queries with answers of b
bits sees s + K b bits. So 2σ is 512 (K + 1) for a seed and answers of 256 bits. -/
def Bits : Prop := ∀ {P Ω : Type} {Y : P → Type} [Fintype Ω] [∀ z, Fintype (Y z)] (S : Scheme P Y) (μ : PMF Ω)
  (g : Ω → Prog P Y (S.PK × S.SK)) (s b K : ℕ), S.keygen = sample μ >>= g → (∀ ω, NoDraw (g ω) ∧ Asks (g ω) K) →
  Fintype.card Ω ≤ 2 ^ s → (∀ z, Fintype.card (Y z) ≤ 2 ^ b) → ∃ C, Sees S C (s + K * b)
end Vrf.Hash.KeyGen
