import Toolkit.Definitions.Reductions
/-! # Statements of Section 7: structure that only the key holder sees -/
namespace Toolkit
noncomputable section
open Matrix

/-! ## Gadget trapdoors -/

/-- The public key `(H, G - H E)`, where `H` is uniform and the columns of the trapdoor `E` are drawn from `χ`. -/
def trapdoorKey {R r m ℓ : Type} [Ring R] [Finite R] [Fintype r] [Fintype m] [Fintype ℓ] (χ : Law (m → R))
    (G : Matrix r ℓ R) : Law (Matrix r m R × Matrix r ℓ R) := do
  let H ← unif (Matrix r m R)
  let E ← columns ℓ χ
  pure (H, G - H * E)

/-- **Theorem 7.1.** For every fixed `G`, a key with `r` rows and `m + ℓ` columns looks uniform. -/
def GadgetTrapdoor : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (ρ n r m ℓ c c' : ℕ) (χ : Law (Fin m → R))
    (G : Matrix (Fin r) (Fin ℓ) R),
    LocalWithResidue R ρ → 11 ≤ r → m = n + r → Inverts B R c → Draws B χ c' →
    Reduces B (Plain R n m χ).adv (vsUniform (trapdoorKey χ G)).adv
      (programs := ℓ) (steps := ℓ * (c' + 2 * (m + 2) ^ 2) + 400 * (m + c + 6) ^ 3)
      (bound := fun ε => ℓ * (1.001 * ε + (ρ : ℝ)⁻¹ ^ n / (ρ - 1)))

/-- The numerical case: a key with 1024 rows and 24576 further columns. -/
def GadgetTrapdoor.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 24))] (G : Matrix (Fin 1024) (Fin 24576) (ZMod (2 ^ 24))),
    Inverts B (ZMod (2 ^ 24)) 64 → Draws B (inRing (ZMod (2 ^ 24)) (Bin 21)) 64 →
    let source := LWE 1024 2048 (2 ^ 24) (Bin 21)
    Reduces B source.adv (vsUniform (trapdoorKey source.error G)).adv
      (programs := 24576) (steps := 2 ^ 42) (bound := fun ε => 24601 * ε + 2⁻¹ ^ 1000)

/-! ## Half of the key can be a public string -/

section
variable {q r k m : ℕ}

/-- The gadget matrix `I ⊗ (1, β, …, β ^ (k - 1))`. A column is named by its block and its place in the block. -/
def gadget (β : ℕ) : Matrix (Fin r) (Fin r × Fin k) (ZMod q) :=
  of fun i j => if i = j.1 then (β : ZMod q) ^ j.2.val else 0

/-- The matrix that agrees with `C` on and above the diagonal of blocks, and with `W` below it. -/
def upperFrom (C W : Matrix (Fin r) (Fin r × Fin k) (ZMod q)) := of fun i j => if i ≤ j.1 then C i j else W i j

/-- A gadget key whose blocks below the diagonal are those of a uniform string `W`, independent of the trapdoor. -/
def halfKey [NeZero q] (r k β : ℕ) (χ : Law (Fin m → ZMod q)) := do
  let W ← unif (Matrix (Fin r) (Fin r × Fin k) (ZMod q))
  let key ← trapdoorKey χ (gadget β)
  pure (key.1, upperFrom key.2 W)
end

/-- The holder of such a key finds short preimages. One program takes `H E + C` and `u`, and returns a vector `z` of digits
with `H (E z) + C z = u`, whatever `H`, `E` and the string `W` are. -/
def FindsPreimages (B : Operations) (q r k β m steps : ℕ) : Prop :=
  ∃ solve : Matrix (Fin r) (Fin r × Fin k) (ZMod q) × (Fin r → ZMod q) → Fin r × Fin k → ZMod q,
    Computes B solve steps ∧
    ∀ (H : Matrix (Fin r) (Fin m) (ZMod q)) (E : Matrix (Fin m) (Fin r × Fin k) (ZMod q)) W u,
      let C := upperFrom (gadget β - H * E) W
      let z := solve (H * E + C, u)
      H *ᵥ (E *ᵥ z) + C *ᵥ z = u ∧ ∀ j, (z j).val < β

/-- **Theorem 7.2.** (a) The key still looks uniform, with the source and the bound of `GadgetTrapdoor`.
(b) Its holder still finds preimages. -/
def HalfKey : Prop :=
  ∀ (B : Operations) (q r k β m : ℕ) [NeZero q] [Arith B (ZMod q)],
    (∀ (ρ n c c' : ℕ) (χ : Law (Fin m → ZMod q)),
      PrimePower q ρ → 11 ≤ r → m = n + r → Inverts B (ZMod q) c → Draws B χ c' →
      Reduces B (Plain _ n m χ).adv (vsUniform (halfKey r k β χ)).adv
        (programs := r * k) (steps := r * k * (c' + 3 * (m + 2) ^ 2) + 401 * (m + c + 6) ^ 3)
        (bound := fun ε => r * k * (1.001 * ε + (ρ : ℝ)⁻¹ ^ n / (ρ - 1)))) ∧
    ∀ c, q ≤ β ^ k → ExtractsDigits B q β c → FindsPreimages B q r k β m (steps := r * (k * (3 * r + c + 2) + 2))

/-- The numerical case: `r = 736`, `k = 8` and `β = 4`. -/
def HalfKey.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 16))],
    let source := LWE 848 1584 (2 ^ 16) (Bin 1)
    (Inverts B (ZMod (2 ^ 16)) 64 → Draws B (inRing (ZMod (2 ^ 16)) (Bin 1)) 8 →
      Reduces B source.adv (vsUniform (halfKey 736 8 4 source.error)).adv
        (programs := 5888) (steps := 2 ^ 41) (bound := fun ε => 5894 * ε + 2⁻¹ ^ 800)) ∧
    (ExtractsDigits B (2 ^ 16) 4 64 → FindsPreimages B (2 ^ 16) 736 8 4 1584 (steps := 2 ^ 24))

/-! ## A matrix that the key holder can multiply quickly -/

/-- A uniform vector of length `N` and weight `t`, as a list of `t` distinct positions with nonzero values (for `t ≤ N`). -/
def sparseList (F : Type) [Zero F] [Finite F] (N t : ℕ) [NeZero N] : Law (Fin t → Fin N × F) :=
  (unif _).cond fun l => Function.Injective (fun a => (l a).1) ∧ ∀ a, (l a).2 ≠ 0

namespace FastProduct
variable (F : Type) (n : ℕ) (p t : ℕ → ℕ)

/-- **Construction 7.3.** The key after `i` rounds consists of the first `p 0` rows and, for each row that round `j` has
appended, a list of `t j` positions and values. -/
def Key : ℕ → Type
  | 0 => Matrix (Fin (p 0)) (Fin n) F
  | i + 1 => Key i × (Fin (p (i + 1) - p i) → Fin (t i) → Fin (p i + n) × F)

/-- It is stored with one cell for each entry, position and value. -/
instance keyLayout : ∀ i, Layout (Key F n p t i)
  | 0 => Layout.array (Fin (p 0)) (Fin n → F)
  | i + 1 => @Layout.prod _ _ (keyLayout i) inferInstance

/-- The first rows are uniform, and so are the sparse vectors. -/
def key [Ring F] [Finite F] [∀ i, NeZero (p i)] : ∀ i, Law (Key F n p t i)
  | 0 => unif (Matrix (Fin (p 0)) (Fin n) F)
  | i + 1 => do pure (← key i, ← (sparseList F (p i + n) (t i)).iid _)

/-- The matrix `Mᵢ` of a key. A new row is the listed combination of the rows of `Mᵢ` and of the identity matrix. -/
def matrix [Ring F] : ∀ i, Key F n p t i → Matrix (Fin (p i)) (Fin n) F
  | 0, M => M
  | i + 1, (earlier, lists) => of fun row =>
    let M := matrix i earlier
    if old : row < p i then M ⟨row, old⟩
    else
      let e := lists ⟨row - p i, by omega⟩
      ∑ a, (e a).2 • Fin.append M (1 : Matrix (Fin n) (Fin n) F) (e a).1

/-- One program takes a key and a vector `x` to the product of the key's matrix and `x`. -/
abbrev Multiplies [Ring F] (B : Operations) (L steps : ℕ) :=
  Computes B (fun x : Key F n p t L × (Fin n → F) => matrix F n p t L x.1 *ᵥ x.2) steps

end FastProduct

open FastProduct in
/-- **Theorem 7.4.** The key is short and is drawn quickly, a product takes about four steps for each of the `T` listed
positions, and the matrix looks uniform if `L` decoding problems are hard. -/
def FastProduct : Prop :=
  ∀ (B : Operations) (F : Type) [Field F] [Fintype F] [Arith B F] (n L c c' c'' : ℕ) (p t : ℕ → ℕ) [∀ i, NeZero (p i)],
    Monotone p → (∀ i < L, t i ≤ p i + n) → Inverts B F c →
    (∀ i < L, Draws B (exactWeight F (Fin (p i + n)) (t i)) c') →
    (∀ i < L, Draws B (sparseList F (p i + n) (t i)) (c'' * t i)) →
    let T := ∑ i ∈ Finset.range L, (p (i + 1) - p i) * t i
    cells (Key F n p t L) = p 0 * n + 2 * T ∧
    Draws B (key F n p t L) (3 * n * p 0 + c'' * T + p L) ∧
    Multiplies F n p t B L (steps := 2 * n * p 0 + 4 * T + (3 * L + 2) * (p L + n)) ∧
    ReducesFrom B (fun i : Fin L => (Dec F (p i) (p i + n) (t i)).adv)
      (vsUniform ((key F n p t L).map (matrix F n p t L))).adv
      (programs := p L - p 0) (steps := p L * c' + 30 * L * (p L + n + c + 5) ^ 3)
      (bound := fun ε => 7 / 2 * ∑ i : Fin L, (p (i + 1) - p i) * ε i)

open FastProduct in
/-- The numerical case: a square matrix of side `2 ^ 15`, with 3720 steps for each row of a product. -/
def FastProduct.Sized : Prop :=
  ∀ (B : Operations) (F : Type) [Field F] [Fintype F] [Arith B F],
    let n := 2 ^ 15
    let p (i : ℕ) := 2 ^ (7 + i)
    let t (i : ℕ) := [18760, 11376, 6336, 3387, 1790, 920, 485, 268].getD i 0
    Inverts B F 256 →
    (∀ i < 8, Draws B (exactWeight F (Fin (p i + n)) (t i)) (2 ^ 30)) →
    (∀ i < 8, Draws B (sparseList F (p i + n) (t i)) (64 * t i)) →
    cells (Key F n p t 8) ≤ 2 ^ 26 ∧ Draws B (key F n p t 8) (2 ^ 31) ∧ Multiplies F n p t B 8 (steps := 3720 * n) ∧
    ReducesFrom B (fun i : Fin 8 => (Dec F (p i) (p i + n) (t i)).adv)
      (vsUniform ((key F n p t 8).map (matrix F n p t 8))).adv
      (programs := 32640) (steps := 2 ^ 57) (bound := fun ε => ∑ i, 448 * 2 ^ i.val * ε i)

end
end Toolkit
