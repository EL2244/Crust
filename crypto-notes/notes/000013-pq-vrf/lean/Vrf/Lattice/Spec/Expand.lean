import Vrf.Lattice.Spec.Keys
/-! # SPEC.md sections 4 and 5: the function, the claim, expansion and the first message -/
namespace Vrf.Lattice
open Common (Bytes)
variable (P : Params)

/-! ## The function and the claim -/
/-- b, from the stream H(0, empty). -/
def inputVec (s : P.Stream) : Vec P.n6 := .of _ (uniform s 0 P.Q)
def dot (b z : Vec P.n6) : Fin P.m → ℤ := fun i => at' (∑ l, b l * z l) i % P.Q
/-- The top β bits of each of m numbers modulo Q, packed. -/
def top (w : Fin P.m → ℤ) : Bytes := pack P.β (List.ofFn fun i => (2 ^ P.β * (w i % P.Q) / P.Q).toNat)
/-- What Out(w) hashes. -/
def digits (w : Fin P.m → ℤ) : Bytes := top P fun i => J * w i
/-- The places P of a claim of n bytes, and its unit U. -/
def Params.places (n : ℕ) : ℕ := 8 * n / P.m
def Params.unit (n : ℕ) : ℕ := P.Q / 2 ^ P.places n
def centres (claim : Bytes) : Fin P.m → ℤ :=
  fun i => (unpack (P.places claim.length) claim i * P.unit claim.length + P.unit claim.length / 2 : ℕ)
def Clear (claim : Bytes) : Prop := ∀ i, let GU : ℤ := P.G * P.unit claim.length
  2 ^ P.β * J * (centres P claim i - GU) / P.Q = 2 ^ P.β * J * (centres P claim i + GU) / P.Q
instance (claim : Bytes) : Decidable (Clear P claim) := by unfold Clear; infer_instance
/-- Step 2 of Verify. -/
def ClaimOk (claim : Bytes) : Prop := 1 ≤ claim.length ∧ claim.length ≤ P.longest ∧ Clear P claim
instance (claim : Bytes) : Decidable (ClaimOk P claim) := by unfold ClaimOk; infer_instance

/-! ## Stretch -/
/-- A form of Cut. `cut d W u` is call number `d` of its layer, on a whole vector, and passes a state along. -/
abbrev Cut (σ : Type) (ℓ n : ℕ) := Fin (ℓ + 1) → ℤ → Vec n → StateM σ (Vec n)
/-- Steps 2 and 3 of Stretch, on the blocks φ. -/
def Masked.digits (M : Masked) {σ : Type} {n : ℕ} (cut : Cut σ M.ℓ n) (φ : Blocks M.ℓ n) : StateM σ (Vec n) := do
  let y ← (List.finRange M.ℓ).foldlM (init := (0 : Vec n)) fun y d => do
    let u ← cut d.castSucc (M.q / M.B : ℕ) fun i => .of fun k => (φ d i k - (M.q / M.B ^ (d.val + 1) : ℕ) * y i k) % M.q
    pure fun i => .of fun k => y i k + M.B ^ d.val * (u i k % M.B)
  let u ← cut (Fin.last _) (M.B ^ M.ℓ) y
  pure fun i => .of fun k => y i k - M.B ^ M.ℓ * u i k
variable {P}
def stretch {σ : Type} (K : Head P) (cut1 : Cut σ P.L1.ℓ P.n1) (cut2 : Cut σ P.L2.ℓ P.n2) (c : R) (z : Vec P.n0) :
    StateM σ (Vec P.n2) := do
  let z1 ← P.L1.digits cut1 (K.K1.phase c z)
  P.L2.digits cut2 (K.K2.phase c z1)
/-- Cut with masks. -/
def masked {σ : Type} {ℓ n : ℕ} (m : Blocks (ℓ + 1) n) : Cut σ ℓ n := fun d W u => pure fun i => .of fun k => (u i k - m d i k) / W

/-! ## Fan -/
/-- c^(j). -/
def strided (τ j : ℕ) (c : R) : R := .of fun u => if u.val % τ = 0 then at' c (j + u) else 0
/-- φ of step 2, for the vector numbered j. -/
def fanPhase (q τ : ℕ) {r n n' : ℕ} (K : Layer r n n') (c : R) (z : ℕ → Vec n') (j : ℕ) : Blocks r n :=
  fun a i => coef (· % q) (K.phase (strided τ j c) (z j) a i)
/-- One layer of stride τ. The new vector j' = j + dτ has j = j' mod τ. -/
def fanLayer (q Δ τ : ℕ) {r n n' : ℕ} (K : Layer r n n') (c : R) (z : ℕ → Vec n') : ℕ → Vec n :=
  fun j' i => ∑ a : Fin r, X ^ (a.val * τ) * part τ r (j' / τ) (coef (· / Δ) (fanPhase q τ K c z (j' % τ) a i))
/-- The vectors after layers 3, 4, 5 and 6, from the result z of Stretch. -/
def fan3 (K : Head P) (c : R) (z : Vec P.n2) := fanLayer P.q P.Δ 1 K.K3 c fun _ => z
def fan4 (K : Head P) (c : R) (z : Vec P.n2) := fanLayer P.q P.Δ 4 K.K4 c (fan3 K c z)
def fan5 (K : Head P) (c : R) (z : Vec P.n2) := fanLayer P.q P.Δ 16 K.K5 c (fan4 K c z)
def fan (K : Head P) (c : R) (z : Vec P.n2) : ℕ → Vec P.n6 := fanLayer P.q P.Δ 64 K.K6 c (fan5 K c z)

/-! ## The first message -/
/-- φ_j, from c[j] and z_j. -/
def bindPhase (K7 : Binding P) (cj : ℤ) (zj : Vec P.n6) : Vec P.bind := fun i => coef (· % P.q) (K7.phase cj zj 0 i)
/-- ψ_j. -/
def valuePhase (b : Vec P.n6) (claim : Bytes) (cj : ℤ) (zj : Vec P.n6) : Fin P.m → ℤ :=
  fun i => (dot P b zj i - cj * centres P claim i) % P.Q
def bindCells (K7 : Binding P) (c : Fin P.T → ℤ) (z : ℕ → Vec P.n6) : Bytes :=
  (List.ofFn fun j : Fin P.T => (bindPhase K7 (c j) (z j)).list.flatMap fun φ : ℤ => toLE P.cell (φ / P.Δ).toNat).flatten
def valueCells (b : Vec P.n6) (claim : Bytes) (c : Fin P.T → ℤ) (z : ℕ → Vec P.n6) : Bytes :=
  (List.ofFn fun j : Fin P.T => (List.ofFn (valuePhase b claim (c j) (z j))).flatMap fun ψ : ℤ =>
    toLE (P.logQ / 8) (ψ - ψ % (P.G * P.unit claim.length)).toNat).flatten
def firstMessage (K7 : Binding P) (b : Vec P.n6) (claim : Bytes) (c : Fin P.T → ℤ) (z : ℕ → Vec P.n6) : Bytes :=
  toLE 2 claim.length ++ claim ++ bindCells K7 c z ++ valueCells b claim c z
/-- Bit j of the challenge, from the stream H(1, first message). -/
def challenge (s : P.Stream) (j : Fin P.T) : ℤ := (word s (j.val / 8) 1 / 2 ^ (j.val % 8) % 2 : ℕ)
/-- An output: 32 bytes. -/
abbrev Output := Fin 32 → Fin 256
/-- The first 32 bytes of a stream. -/
def output (s : P.Stream) : Output := fun i => Fin.ofNat 256 (word s i 1)
end Vrf.Lattice
