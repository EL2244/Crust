import NearLinearGoldreich.Stretch
import ThreeXors.Pads.Splitting.MovingWindows
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses

/-! # The stations of the proof

Either assumption gives pseudorandom noisy parities (`Parities`). These give the three things that the scheme of Three
XORs needs: an array of tables that splits (`Split`), a shallow weak pseudorandom function, and a hard hint problem.
The last two are `HasWeakPrf` and `HintHardAt` of Three XORs. "At level L" means size 2^L and advantage `lv L` = 2^-L. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Filter Finset Pke Pke.Keys Pke.WeakPrfs.Lin

/-! ## Noisy parities -/

/-- K pointers, each of which maps an address of m bits to a position of v bits. -/
abbrev Wiring (m v K : ℕ) : Type := Fin K → V m → V v
/-- K secrets of 2^v bits each. -/
abbrev Secrets (v K : ℕ) : Type := Fin K → V v → F2

/-- The sum of one bit from every secret, at the positions to which the address α points. -/
def parity {m v K : ℕ} (σ : Secrets v K) (p : Wiring m v K) (α : V m) : F2 := ∑ a, σ a (p a α)

/-- The problem Par(m, v, K, b) is (S, ε)-hard: a uniform wiring and all its parities, each with one noise bit of bias b,
look uniform. A noise bit is any function e of a uniform coin that is 1 with probability (1 - b)/2. -/
def ParitiesHard (m v K : ℕ) (b : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ (Coin : Type) [Finite Coin] [Nonempty Coin] (e : Coin → F2), (unif Coin).pr (e · = 1) = (1 - b) / 2 →
    Pseudorandom S ε fun ω : Wiring m v K × Secrets v K × (V m → Coin) =>
      (ω.1, fun α => parity ω.2.1 ω.1 α + e (ω.2.2 α))

/-- **(Parities)**, for ξ = 1/r. Addresses may be s(v)/2 bits longer than pointers, and the bias may be up to v^(-ξ/3).
With polynomially many pointers, the problem is hard at any polynomial level. -/
def Parities (r : ℕ) : Prop := ∀ A, ∃ C, ∀ᶠ v : ℕ in atTop, ∀ (m K : ℕ) (b : ℝ),
  m ≤ v + surplus r v / 2 → v ^ C ≤ K → 0 < b → b ^ (3 * r) * v ≤ 1 → ParitiesHard m v K b (2 ^ v ^ A) (lv (v ^ A))

/-! ## Arrays that split

A table is a function of the coordinates X, and `Bl W` is the space of the tables that ignore the coordinates in W. -/

/-- A set of coordinates that is partitioned into columns, some of which may be empty. -/
structure Partitioned (X : Type) : Type where
  set : Finset X
  columns : ℕ
  column : X → Fin columns

variable {X : Type}

/-- The sums of tables that are each blind to a column of G. If a column is empty, these are all tables. -/
def Thin (G : Partitioned X) : Submodule F2 (Table X) := ⨆ k, Bl {x ∈ G.set | G.column x = k}

/-- The array F splits over Y modulo Θ into n products. However Y is cut into two sides, with one cut for each product,
every entry is a sum of products P Q modulo Θ. Here P depends on the first index and on one side of the cut, and Q on
the second index and on the other side. -/
def Splits [DecidableEq X] {A B : Type} (Y : Finset X) (Θ : Submodule F2 (Table X)) (n : ℕ) (F : A → B → Table X) : Prop :=
  ∀ S : Fin n → Finset X, ∃ (P : Fin n → A → Table X) (Q : Fin n → B → Table X),
    (∀ j α, P j α ∈ Bl (Y \ S j)) ∧ (∀ j β, Q j β ∈ Bl (Y ∩ S j)) ∧ ∀ α β, F α β + ∑ j, P j α * Q j β ∈ Θ

/-- A c-wide family: Y and eight partitioned sets, all disjoint. The number of columns of each set is at least the
c-th power of the size of everything before it. -/
structure IsWide (c ℓ : ℕ) (Y : Finset X) (G : Fin 8 → Partitioned X) : Prop where
  outside : ∀ i, Disjoint Y (G i).set
  disjoint : Pairwise fun i j => Disjoint (G i).set (G j).set
  many : ∀ i, (ℓ + #Y + ∑ j ∈ Iio i, #(G j).set) ^ c ≤ (G i).columns
  few : ∀ i, (G i).columns ≤ #(G i).set

/-- **(Split)** at the scale z and the level L. There are N = z^g coordinates, and ℓ = z^6 and u = z^4. For every wide
family there is a pseudorandom array that always splits into 2^u products. -/
def Split (c g z L : ℕ) : Prop := ∀ (Y : Finset (Fin (z ^ g))) (G : Fin 8 → Partitioned (Fin (z ^ g))), IsWide c (z ^ 6) Y G →
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (F : Ω → V (4 * z ^ 6) → V (4 * z ^ 6) → Table (Fin (z ^ g))),
    Pseudorandom (2 ^ L) (lv L) F ∧ ∀ ω, Splits Y (⨆ i, Thin (G i)) (2 ^ z ^ 4) (F ω)

/-- **(Shallow)** at the scale z and the level L. -/
def Shallow (g z L : ℕ) : Prop := HasWeakPrf (z ^ g) (3 * z) z L

/-- **(Hint)** at the scale z and the level L. -/
def Hint (z L : ℕ) : Prop := HintHardAt (5 * z) L

/-- A condition holds at every level z^A, for all large scales z. -/
def AtAllLevels (P : ℕ → ℕ → Prop) : Prop := ∀ A, ∀ᶠ z : ℕ in atTop, P z (z ^ A)

end NearLinearGoldreich
