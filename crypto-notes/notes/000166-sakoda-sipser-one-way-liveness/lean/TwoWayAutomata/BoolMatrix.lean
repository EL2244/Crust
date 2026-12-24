import TwoWayAutomata.Definitions

/-!
# Boolean matrices

The monoid `B_H`. The product of a word records its paths.
-/

namespace TwoWayAutomata.BoolMatrix

variable {α H : Type} {A B : BoolMatrix H} {u v x y z : H}

@[simp] theorem mem_one : (x, y) ∈ (1 : BoolMatrix H) ↔ x = y := .rfl
@[simp] theorem mem_mul : (x, z) ∈ A * B ↔ ∃ y, (x, y) ∈ A ∧ (y, z) ∈ B := .rfl
@[simp] theorem mem_perm {g : Equiv.Perm H} : (x, y) ∈ perm g ↔ g x = y := .rfl
@[simp] theorem mem_addEdge : (x, y) ∈ addEdge u v ↔ x = y ∨ (x = u ∧ y = v) := by simp [addEdge, or_comm]
@[simp] theorem mem_breakLane : (x, y) ∈ breakLane z ↔ x = y ∧ x ≠ z := by grind [breakLane, SetRel.mem_id]

theorem ne_empty_iff : A ≠ ∅ ↔ ∃ x y, (x, y) ∈ A := Set.nonempty_iff_ne_empty.symm.trans Prod.exists

/-- The product of a word joins `u` to `v` if and only if the layered graph has a path from `u` to `v`. -/
theorem mem_prod_iff (layer : α → BoolMatrix H) (w : List α) :
    (u, v) ∈ (w.map layer).prod ↔
      ∃ p : ℕ → H, p 0 = u ∧ (∀ i (_ : i < w.length), (p i, p (i + 1)) ∈ layer w[i]) ∧ p w.length = v := by
  induction w generalizing u with
  | nil => exact ⟨fun h => ⟨fun _ => u, rfl, nofun, h⟩, fun ⟨_, hu, _, hv⟩ => hu.symm.trans hv⟩
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, mem_mul, ih]
    constructor
    · rintro ⟨_, first, p, rfl, rest, last⟩
      refine ⟨fun | 0 => u | i + 1 => p i, rfl, ?_, last⟩
      rintro (_ | i) hi
      exacts [first, rest i (Nat.lt_of_succ_lt_succ hi)]
    · rintro ⟨p, rfl, path, last⟩
      exact ⟨p 1, path 0 (Nat.succ_pos _), fun i => p (i + 1), rfl,
        fun i hi => path (i + 1) (Nat.succ_lt_succ hi), last⟩

/-- Paths from a set `S` to a set `T`, in terms of the product. -/
theorem exists_path_iff (layer : α → BoolMatrix H) (w : List α) (S T : H → Prop) :
    (∃ p : ℕ → H, S (p 0) ∧ (∀ i (_ : i < w.length), (p i, p (i + 1)) ∈ layer w[i]) ∧ T (p w.length)) ↔
      ∃ u v, S u ∧ (u, v) ∈ (w.map layer).prod ∧ T v := by
  simp only [mem_prod_iff]
  exact ⟨fun ⟨p, hS, path, hT⟩ => ⟨_, _, hS, ⟨p, rfl, path, rfl⟩, hT⟩,
    fun ⟨_, _, hS, ⟨p, hu, path, hv⟩, hT⟩ => ⟨p, hu ▸ hS, path, hv ▸ hT⟩⟩

/-! ## Permuting the lanes -/

theorem perm_one : perm (1 : Equiv.Perm H) = 1 := Function.graph_id

/-- Matrices compose from left to right, and permutations from right to left. -/
theorem perm_mul (g g' : Equiv.Perm H) : perm (g * g') = perm g' * perm g := Function.graph_comp g g'

theorem conj_eq {g : Equiv.Perm H} (h : ∀ x y, (x, y) ∈ A ↔ (g x, g y) ∈ B) : perm g⁻¹ * A * perm g = B :=
  Set.ext <| Prod.forall.2 <| g.surjective.forall₂.2 <| by simpa using h

theorem conj_addEdge (g : Equiv.Perm H) : perm g⁻¹ * addEdge u v * perm g = addEdge (g u) (g v) := conj_eq (by simp)

theorem conj_breakLane (g : Equiv.Perm H) : perm g⁻¹ * breakLane z * perm g = breakLane (g z) := conj_eq (by simp)

/-- The matrices `I + E_uv` are all conjugate under permutations. -/
theorem exists_conj_addEdge (huv : u ≠ v) (hxy : x ≠ y) :
    ∃ g : Equiv.Perm H, perm g⁻¹ * addEdge u v * perm g = addEdge x y := by
  obtain ⟨g, rfl, rfl⟩ := MulAction.is_two_pretransitive_iff.1 (Equiv.Perm.isMultiplyPretransitive H 2) huv hxy
  exact ⟨g, conj_addEdge g⟩

/-! ## Passing to fewer lanes -/

/-- The lanes in `S` run straight, and the others are broken. This is the paper's `J`. -/
def diagonal (S : Set H) : BoolMatrix H := {(x, y) | x = y ∧ x ∈ S}

/-- A matrix on the lanes in `S`, as a matrix on all the lanes. -/
def extend {S : Set H} (A : BoolMatrix S) : BoolMatrix H := {(x, y) | ∃ hx hy, (⟨x, hx⟩, ⟨y, hy⟩) ∈ A}

/-- What is left of a matrix when the lanes outside `S` are ignored. -/
def restrict (S : Set H) (A : BoolMatrix H) : BoolMatrix S := {(x, y) | (x.1, y.1) ∈ A}

variable {S : Set H}

@[simp] theorem mem_diagonal : (x, y) ∈ diagonal S ↔ x = y ∧ x ∈ S := .rfl
@[simp] theorem mem_extend {A : BoolMatrix S} : (x, y) ∈ A.extend ↔ ∃ hx hy, (⟨x, hx⟩, ⟨y, hy⟩) ∈ A := .rfl
@[simp] theorem mem_restrict {x y : S} : (x, y) ∈ A.restrict S ↔ (x.1, y.1) ∈ A := .rfl

theorem restrict_one : (1 : BoolMatrix H).restrict S = 1 := by ext ⟨x, y⟩; simp [Subtype.ext_iff]

theorem extend_mul_mul_extend (A B : BoolMatrix S) (Q : BoolMatrix H) :
    A.extend * Q * B.extend = (A * Q.restrict S * B).extend := by
  ext ⟨x, y⟩; simp only [mem_mul, mem_extend, mem_restrict, Subtype.exists]; grind

theorem restrict_mul_extend_mul (A : BoolMatrix S) (Q : BoolMatrix H) :
    (Q * A.extend * Q).restrict S = Q.restrict S * A * Q.restrict S := by
  ext ⟨x, y⟩; simp only [mem_mul, mem_extend, mem_restrict, Subtype.exists]; grind

theorem extend_mul (A B : BoolMatrix S) : (A * B).extend = A.extend * B.extend := by
  simpa only [restrict_one, mul_one] using (extend_mul_mul_extend A B 1).symm

/-- Between `Q A Q` and `Q B Q`, a matrix `Q'` acts as the restriction of `Q Q' Q`. -/
theorem sandwich_mul_mul_sandwich (A B : BoolMatrix S) (Q Q' : BoolMatrix H) :
    Q * A.extend * Q * Q' * (Q * B.extend * Q) = Q * (A * (Q * Q' * Q).restrict S * B).extend * Q := by
  rw [← extend_mul_mul_extend]; simp only [mul_assoc]

/-- If `Q` is idempotent and is the identity on `S`, then the map `A ↦ Q A Q` is multiplicative. -/
theorem sandwich_mul_sandwich {Q : BoolMatrix H} (hQ : IsIdempotentElem Q) (hS : Q.restrict S = 1)
    (A B : BoolMatrix S) : Q * A.extend * Q * (Q * B.extend * Q) = Q * (A * B).extend * Q := by
  simpa only [mul_one, hQ.eq, hS] using sandwich_mul_mul_sandwich A B Q 1

end TwoWayAutomata.BoolMatrix
