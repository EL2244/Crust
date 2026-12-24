import Vrf.Lattice.Statement.Laws
import Vrf.Math.Cosets.Statement
import Vrf.Math.Negacyclic.Statement
import Vrf.Math.Leftover.Statement
/-! # Lemma 7, layer by layer: definitions and statements -/
noncomputable section
namespace Vrf.Lattice.Unpred
open Classical Common Vrf.Lattice.Streams Vrf.Math Vrf.Math.Negacyclic Vrf.Leftover Finset
open scoped ENNReal

/-! ## One layer, over a uniform matrix -/
/-- A uniform matrix modulo q, by its representatives. -/
def anyMat (q r n n' : ℕ) [NeZero q] : PMF (Mat r n n') :=
  (unif (Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q))).map liftMat
/-- Two families of phases differ by A·x and a fixed offset modulo q. -/
def Apart (q : ℕ) {r n n' : ℕ} (x : Vec n') (off : Blocks r n) (φ φ' : Mat r n n' → Blocks r n) : Prop :=
  ∀ A a i k, φ A a i k - φ' A a i k ≡ A.app x a i k + off a i k [ZMOD q]
def Agree (m : ℤ) {n : ℕ} (z z' : Vec n) : Prop := ∀ i k, z i k ≡ z' i k [ZMOD m]
/-- The result of layer 1 or 2 under the masks m. -/
def cut (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) : Vec n := ((M.digits (masked m) φ).run ()).1
/-- The places below w that one new vector of Fan takes from a row. -/
def taken (τ r w : ℕ) : ℕ := #{u ∈ range w | u / τ % r = 0}

/-- Phases of two inputs under one layer, and under a layer that is made from the matrix. -/
def Phases : Prop := ∀ (q r n n' : ℕ) (M e : Blocks r n) (s z z' : Vec n') (c c' : R),
  Apart q (z - z') 0 (fun A => (Layer.make q A M e s).phase c z) (fun A => (Layer.make q A M e s).phase c z') ∧
  Apart q (fun l => z l - z' l - (c - c') * s l) (fun a i => (c - c') * (M a i + e a i))
    (fun A => (Layer.make q A M e s).phase c z) fun A => (Layer.make q A M e s).phase c' z'
/-- **Layers 1 and 2.** If x is nonzero modulo 2^s, each coefficient of the results agrees modulo B with chance 2/B at most. -/
def MaskedStep : Prop := ∀ (M : Masked) [NeZero M.q] (n n' s : ℕ) (x : Vec n') off φ φ' (m m' : Blocks (M.ℓ + 1) n),
  0 < M.ℓ → 0 < M.logB → s + M.logB ≤ M.logq → Cosets.Nonzero (2 ^ s) x → Apart M.q x off φ φ' →
  mean (anyMat M.q M.ℓ n n') (fun A => ind (Agree M.B (cut M m (φ A)) (cut M m' (φ' A)))) ≤ (2 / M.B) ^ (256 * n)
/-- A result lies less than B^ℓ above its last mask. -/
def CutRange : Prop := ∀ (M : Masked) (n : ℕ) (m : Blocks (M.ℓ + 1) n) φ i k,
  m (Fin.last _) i k ≤ cut M m φ i k ∧ cut M m φ i k < m (Fin.last _) i k + M.B ^ M.ℓ
/-- A nonzero vector of size at most b makes windows of width w onto. -/
def Small : Prop := ∀ (q b κ w n : ℕ) (x : Vec n), q.Prime → (256 * b ^ 2) ^ 256 < q ^ (2 * (κ + 1)) → w + κ ≤ 256 →
  x ≠ 0 → (∀ l k, |x l k| ≤ b) → Onto w (red q x)
/-- **Floors** at the places s + u of every row, for u in a set U below w: they agree, or agree modulo 4. -/
def FloorStep : Prop := ∀ (q Δ r n n' w s : ℕ) [NeZero q] (U : Finset ℕ) (x : Vec n') off (φ φ' : Mat r n n' → Blocks r n),
  0 < Δ → (∀ u ∈ U, u < w ∧ s + u < 256) → Onto w (red q x) → Apart q x off φ φ' →
  let f (ψ : Blocks r n) a i u := at' (ψ a i) (s + u) % q / Δ
  mean (anyMat q r n n') (fun A => ind (∀ a i, ∀ u ∈ U, f (φ A) a i u = f (φ' A) a i u)) ≤
    (2 / ((q - 1) / Δ : ℕ)) ^ (r * n * #U) ∧
  (q ≡ 1 [MOD 4 * Δ] → 50 < q →
    mean (anyMat q r n n') (fun A => ind (∀ a i, ∀ u ∈ U, f (φ A) a i u ≡ f (φ' A) a i u [ZMOD 4])) ≤ (51 / 100) ^ (r * n * #U))
/-- **Layers 3 to 6.** The new vector j agrees, or agrees modulo 4. -/
def FanStep : Prop := ∀ (q Δ τ r n n' w j : ℕ) [NeZero q] (K K' : Mat r n n' → Layer r n n') (c c' : R) (z z' : ℕ → Vec n') x off,
  0 < Δ → r * τ ∣ 256 → j < r * τ → w ≤ 256 → Onto w (red q x) →
  Apart q x off (fun A => (K A).phase (strided τ (j % τ) c) (z (j % τ))) (fun A => (K' A).phase (strided τ (j % τ) c') (z' (j % τ))) →
  let f A := fanLayer q Δ τ (K A) c z j; let f' A := fanLayer q Δ τ (K' A) c' z' j
  mean (anyMat q r n n') (fun A => ind (f A = f' A)) ≤ (2 / ((q - 1) / Δ : ℕ)) ^ (r * n * taken τ r w) ∧
  (q ≡ 1 [MOD 4 * Δ] → 50 < q → mean (anyMat q r n n') (fun A => ind (Agree 4 (f A) (f' A))) ≤ (51 / 100) ^ (r * n * taken τ r w))
/-- **The binding rows.** The cells agree at one test at least. -/
def BindStep : Prop := ∀ (P : Params) [NeZero P.q] (w : ℕ) (K K' : Mat 1 P.bind P.n6 → Binding P) (c c' : Fin P.T → ℤ) z z'
  (j : Fin P.T) x off, P.Sized → w ≤ 256 → Onto w (red P.q x) →
  Apart P.q x off (fun A => (K A).phase (c j) (z j)) (fun A => (K' A).phase (c' j) (z' j)) →
  mean (anyMat P.q 1 P.bind P.n6) (fun A => ind (bindCells (K A) c z = bindCells (K' A) c' z')) ≤ (2 / P.p) ^ (P.bind * w)

/-! ## Matrices from the hash -/
/-- The matrix that a uniform stream gives. -/
def matLaw (L q r n n' : ℕ) : PMF (Mat r n n') := (unif (Stream L)).map (Mat.draw r n n' q)
/-- It is uniform unless the stream runs out. -/
def Drawn : Prop := ∀ (L q r n n' : ℕ) [NeZero q] (g : Mat r n n' → ℝ≥0∞), (∀ A, g A ≤ 1) →
  mean (matLaw L q r n n') g ≤ mean (anyMat q r n n') g + runOut L 0 q (256 * n' * n * r)
/-- The part of a draw from κ that put overwrites has the law μ and is independent of the rest. -/
def Anew {α β : Type} (κ : PMF α) (μ : PMF β) (put : α → β → α) : Prop :=
  ∀ g : α → ℝ≥0∞, mean κ g = mean κ fun a => mean μ fun b => g (put a b)
/-- Each shared matrix may be drawn anew. -/
def Redraw : Prop := ∀ P : Params, let κ := sharedLaw P; let μ (q : ℕ) {r n n' : ℕ} := matLaw P.stream q r n n'
  Anew κ (μ P.L1.q) (fun A M => { A with A1 := M }) ∧ Anew κ (μ P.L2.q) (fun A M => { A with A2 := M }) ∧
  Anew κ (μ P.q) (fun A M => { A with A3 := M }) ∧ Anew κ (μ P.q) (fun A M => { A with A4 := M }) ∧
  Anew κ (μ P.q) (fun A M => { A with A5 := M }) ∧ Anew κ (μ P.q) fun A M => { A with A6 := M }

/-! ## The chain -/
variable (P : Params)
/-- The chance that two states with the same c are related, over the shared matrices. -/
def pairs (S : Secrets P) (c : Fin P.T → ℤ) (E : Head P → State P → State P → Prop) : ℝ≥0∞ :=
  mean (sharedLaw P) fun A => clash (withC P c) 1 (E (.make A S))
/-- The difference of two inputs leaves some window of 64 coefficients short of uniform. It does so if it is 0 modulo q. -/
def Stuck {n : ℕ} (z z' : Vec n) : Prop := ¬ Onto 64 (red P.q (z - z'))
/-- The inputs of each layer clash with chance ε at most. These are the forms that Lemma 8 uses. -/
structure Clashes (ε : ℝ≥0∞) : Prop where
  one : ∀ c, clash (withC P c) 1 (fun y y' => Agree4 y.2.1 y'.2.1) ≤ ε
  two : ∀ S c, pairs P S c (fun K y y' => Agree4 (y.first K) (y'.first K)) ≤ ε
  three : ∀ S c, pairs P S c (fun K y y' => Stuck P (y.stretch K) (y'.stretch K)) ≤ ε
  four : ∀ S c, ∀ j < 4, pairs P S c (fun K y y' => Stuck P (fan3 K (low c) (y.stretch K) j) (fan3 K (low c) (y'.stretch K) j)) ≤ ε
  five : ∀ S c, ∀ j < 16, pairs P S c (fun K y y' => Stuck P (fan4 K (low c) (y.stretch K) j) (fan4 K (low c) (y'.stretch K) j)) ≤ ε
  six : ∀ S c, ∀ j < 64, pairs P S c (fun K y y' => Stuck P (fan5 K (low c) (y.stretch K) j) (fan5 K (low c) (y'.stretch K) j)) ≤ ε
  bind : ∀ S c, ∀ j < P.T, pairs P S c (fun K y y' => Stuck P (y.expand K j) (y'.expand K j)) ≤ ε
  dot : ∀ S c, ∀ j < P.T, pairs P S c (fun K y y' => Agree4 (y.expand K j) (y'.expand K j)) ≤ ε
  cells : ∀ S c, mean (sharedLaw P) (fun A => mean (bindingLaw P) fun A7 => clash (withC P c) 1 fun y y' =>
    bindCells (.make A7 S) c (y.expand (.make A S)) = bindCells (.make A7 S) c (y'.expand (.make A S))) ≤ ε
/-- (a/b)^n ≤ 2^-N. -/
def Below (a b n N : ℕ) : Prop := a ^ n * 2 ^ N ≤ b ^ n
/-- What the chain uses of the parameters. Sixteen terms are at most 2^-(e + 4) each. -/
structure Margin (e : ℕ) : Prop where
  (sized : P.Sized) (long : Long P) (prime : P.q.Prime)
  digits : P.L1.logB = 2 ∧ 2 + P.L1.logB ≤ P.L1.logq ∧ 2 + P.L2.logB ≤ P.L2.logq
  norm : (256 * P.p ^ 2) ^ 256 < P.q ^ (2 * (192 + 1)) ∧ P.q ≡ 1 [MOD 4 * P.Δ] ∧ 50 < P.q ∧ 0 < P.T
  masks : 16 ≤ P.var ∧ 2 ^ 22 + P.L2.B ^ P.L2.ℓ ≤ P.p ∧ 3000 * (2 * (P.var * P.L2.Λ)) ≤ 2 ^ 42 ∧ 1024 * P.n2 * 2 ^ (e + 4) ≤ 2 ^ 3000
  shares : e + 4 ≤ 3000 ∧ Below 1 3 (256 * P.n0) (e + 4) ∧ Below 2 P.L1.B (256 * P.n1) (e + 4) ∧ Below 2 P.L2.B (256 * P.n2) (e + 4) ∧
    Below 2 P.p (4 * P.n2 * 16) (e + 4) ∧ Below 51 100 (P.r6 * P.n6 * 64) (e + 4) ∧ Below 2 P.p (P.bind * 64) (e + 4)
def Chain : Prop := ∀ P e, Margin P e → Clashes P (2⁻¹ ^ e)
def Margins : Prop := Margin cat1 1020 ∧ Margin cat3 1530 ∧ Margin cat5 2040 ∧ Margin tight 1020
/-- The forms of the page follow. -/
def Page : Prop := ∀ (P : Params) (e : ℕ), 1 < P.q → Clashes P (2⁻¹ ^ e) → Unpredictable P e ∧ (170 ≤ e → Tags P e)
end Vrf.Lattice.Unpred
