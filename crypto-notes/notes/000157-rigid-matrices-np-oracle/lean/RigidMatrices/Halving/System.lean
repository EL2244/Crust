import RigidMatrices.BitVec
import RigidMatrices.Claims.Program
import RigidMatrices.Halving.KnownMatrix
import RigidMatrices.System.Language
import RigidMatrices.System.Numbering

/-!
# Invariant systems of matrix equations

An unknown is a family of `2 ^ j` matrices, and an equation holds for all members of its families at once. A round can
therefore pack the thin factors of `k` members into one matrix, and save equations as well as unknowns.

The paper's linear equations are here built from sums, translations of the index, and products with known sparse
matrices. Its sparse boundary constraints stay in the system, since each round makes their matrices as sparse as before.
As in the paper's extended systems, an equation can also say that matrices have their entries in a code.
-/

noncomputable section

namespace RigidMatrices

/-- A family of matrices of order `2 ^ ν`, indexed by the strings of `j` bits. Each entry has a value at each of `n`
places. -/
abbrev Family (K : Type) (ν n j : ℕ) : Type := BitVec j → Square (2 ^ ν) (Fin n → K)

/-- One equation of each kind, between unknowns with the names `0, …, W - 1`. -/
structure Equations (K : Type) (φ : Format) (ν n j W : ℕ) where
  (sum product : Fin 3 → Fin W)
  member : CodeName → Fin φ.length → Fin W
  (original translate : Fin W)
  offset : BitVec j
  known : Fin W
  value : BitVec j → KnownMatrix ν (Fin n → K)

/-- A system with `W` unknowns, `W` equations of each kind, and `V` unknowns whose values are prescribed in full. -/
structure System (K : Type) (φ : Format) (ν n j W V : ℕ) where
  equations : Fin W → Equations K φ ν n j W
  boundary : Fin V → Fin W × Family K ν n j

variable {K : Type} [Field K] {φ : Format} {ν n j W V : ℕ} (T : Tables K φ (2 ^ ν) n)

/-- What the equations say about the values `X` of the unknowns. -/
structure Equations.Hold (e : Equations K φ ν n j W) (X : Fin W → Family K ν n j) : Prop where
  sum : X (e.sum 0) + X (e.sum 1) = X (e.sum 2)
  product : X (e.product 0) * X (e.product 1) = X (e.product 2)
  member : ∀ c ℓ, T.Member c fun k => X (e.member c k) ℓ
  translate : ∀ ℓ, X e.translate ℓ = X e.original (ℓ ^^^ e.offset)
  known : ∀ ℓ, X e.known ℓ = (e.value ℓ).toMatrix

/-- `X` is a solution of the system. -/
structure System.Solves (s : System K φ ν n j W V) (X : Fin W → Family K ν n j) : Prop where
  equations : ∀ i, (s.equations i).Hold T X
  boundary : ∀ i, X (s.boundary i).1 = (s.boundary i).2

/-- The system has a solution. -/
def System.Satisfiable (s : System K φ ν n j W V) : Prop := ∃ X, s.Solves T X

instance : Alphabet CodeName := ⟨inferInstance⟩

instance [Finite K] {N : ℕ} : Data (Tables K φ N n) := .comap fun T => (T.check, T.const)

instance [Finite K] : Data (Equations K φ ν n j W) :=
  .comap fun e => (e.sum, e.product, e.member, e.original, e.translate, e.offset, e.known, e.value)

instance [Finite K] : Data (System K φ ν n j W V) := .comap fun s => (s.equations, s.boundary)

/-! ## The systems as a language -/

/-- The true equations between families. -/
inductive System.Fact (j : ℕ)
  | sum (x y : Family K ν n j)
  | product (x y : Family K ν n j)
  | member (c : CodeName) (x : Fin φ.length → Family K ν n j) (holds : ∀ ℓ, T.Member c fun k => x k ℓ)
  | translate (x : Family K ν n j) (offset : BitVec j)
  | known (x : Family K ν n j) (sparse : ∀ ℓ, Sparse (2 ^ (ν / 16)) (x ℓ))
  | boundary (x : Family K ν n j)

variable {T} in
/-- One of the equations states the given fact, when each family is called by its name. -/
def Equations.State (name : Family K ν n j → ℕ) (e : Equations K φ ν n j W) : System.Fact T j → Prop
  | .sum x y => e.sum 0 = name x ∧ e.sum 1 = name y ∧ e.sum 2 = name (x + y)
  | .product x y => e.product 0 = name x ∧ e.product 1 = name y ∧ e.product 2 = name (x * y)
  | .member c x _ => ∀ k, e.member c k = name (x k)
  | .translate x c => e.original = name x ∧ e.offset = c ∧ e.translate = name fun ℓ => x (ℓ ^^^ c)
  | .known x _ => e.known = name x ∧ ∀ ℓ, (e.value ℓ).toMatrix = x ℓ
  | .boundary _ => True

/-- The verifier may spend `N ^ 1.9` on each matrix of an equation, and `N²` on each that is prescribed in full. -/
def System.language (j W V slack : ℕ) : Language (System K φ ν n j W V) (Family K ν n j) where
  Solves s X := s.Solves T fun i => X i
  Fact := Fact T j
  dense f := f matches .boundary _
  Contains s name f := (∃ i, (s.equations i).State name f) ∧
    ∀ x, f = .boundary x → ∃ i, (s.boundary i).1 = name x ∧ (s.boundary i).2 = x
  cost := 2 ^ (j + 19 * ν / 10)
  denseCost := 2 ^ (j + 2 * ν)
  slack := slack

theorem System.language_satisfiable {slack : ℕ} {s : System K φ ν n j W V} :
    (language T j W V slack).Satisfiable s ↔ s.Satisfiable T :=
  ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨X, h⟩ => ⟨fun i => if h : i < W then X ⟨i, h⟩ else 0, by simpa [language] using h⟩⟩

/-! ## True equations fit into one satisfiable system -/

section
variable {T} {name : Family K ν n j → Fin W} {X : Fin W → Family K ν n j}

/-- The families that a true equation mentions. -/
def System.Fact.values : System.Fact T j → List (Family K ν n j)
  | .sum x y => [x, y, x + y]
  | .product x y => [x, y, x * y]
  | .member _ x _ => .ofFn x
  | .translate x c => [x, fun ℓ => x (ℓ ^^^ c)]
  | .known x _ | .boundary x => [x]

/-- If some unknown is zero, there is a true equation of each kind. -/
theorem Equations.exists_hold {i : Fin W} (zero : X i = 0) : ∃ e : Equations K φ ν n j W, e.Hold T X := by
  obtain ⟨empty, isZero⟩ := KnownMatrix.exists_eq (ν := ν) (R := Fin n → K) .zero
  refine ⟨⟨fun _ => i, fun _ => i, fun _ _ => i, i, i, 0, i, fun _ => empty⟩, ?_⟩
  constructor <;> simp [zero, isZero, Tables.Member, Tables.IsWord]

/-- One of them can be exchanged for any true equation whose families have names. -/
theorem Equations.Hold.exchange {e : Equations K φ ν n j W} (h : e.Hold T X) (f : System.Fact T j)
    (named : ∀ x ∈ f.values, X (name x) = x) :
    ∃ e' : Equations K φ ν n j W, e'.Hold T X ∧ e'.State (fun x => name x) f := by
  cases f <;> simp only [System.Fact.values, List.forall_mem_cons, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff] at named
  case sum x y =>
    exact ⟨{ e with sum := ![name x, name y, name (x + y)] }, { h with sum := by simp [named] }, rfl, rfl, rfl⟩
  case product x y =>
    exact ⟨{ e with product := ![name x, name y, name (x * y)] }, { h with product := by simp [named] }, rfl, rfl, rfl⟩
  case member c x holds =>
    refine ⟨{ e with member := fun c' k => if c' = c then name (x k) else e.member c' k },
      { h with member := fun c' ℓ => ?_ }, by simp [State]⟩
    by_cases same : c' = c
    · simpa [same, named] using holds ℓ
    · simpa [same] using h.member c' ℓ
  case translate x c =>
    exact ⟨{ e with original := name x, offset := c, translate := name fun ℓ => x (ℓ ^^^ c) },
      { h with translate := by simp [named] }, rfl, rfl, rfl⟩
  case known x sparse =>
    choose value same using fun ℓ => KnownMatrix.exists_eq (sparse ℓ)
    exact ⟨{ e with known := name x, value }, { h with known := by simp [named, same] }, rfl, same⟩
  case boundary => exact ⟨e, h, trivial⟩

end

/-- Name the families that occur, and list the equations. -/
theorem System.hasRoom {slack w : ℕ} (room : (φ.length + 3) * w < W) (small : W ≤ 2 ^ ν) :
    (language T j W V slack).HasRoom (2 ^ ν) w V := by
  intro (facts : List (Fact T j)) length dense
  have few : (φ.length + 3) * facts.length < W := (Nat.mul_le_mul_left _ length).trans_lt room
  obtain ⟨name, X, zero, named⟩ := exists_names facts Fact.values 0 (fun f => by cases f <;> simp [Fact.values]) few
  obtain ⟨padding, holds⟩ := Equations.exists_hold (T := T) (X := fun i : Fin W => X i) zero
  obtain ⟨equations, hold, state⟩ := exists_table (W := W) facts (by rw [Nat.add_mul] at few; omega)
    (Holds := fun e => e.Hold T fun i => X i) (Equations.State fun x => name x) holds
    fun f mem => holds.exchange f (named f mem)
  obtain ⟨boundary, prescribed, listed⟩ := exists_table _ (List.countP_eq_length_filter ▸ dense)
    (Holds := fun e : Fin W × Family K ν n j => X e.1 = e.2)
    (fun e (f : Fact T j) => ∀ x, f = .boundary x → e = (name x, x)) (padding := (name 0, 0)) zero fun f mem => by
      obtain ⟨mem, dense⟩ := List.mem_filter.1 mem
      cases f with
      | boundary x => exact ⟨(name x, x), named _ mem x (by simp [Fact.values]), by simp⟩
      | _ => cases dense
  refine ⟨⟨equations, boundary⟩, fun x => name x, fun x => (name x).2.trans_le small, fun f mem => ⟨state f mem, ?_⟩,
    X, hold, prescribed⟩
  rintro x rfl
  exact (listed _ (List.mem_filter.2 ⟨mem, rfl⟩)).imp fun i h => by simp [h x rfl]

end RigidMatrices
