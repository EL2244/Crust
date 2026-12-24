import DepthHierarchy.Arithmetic.Provable.Uniform
import DepthHierarchy.Formulas.Ordering
/-!
# Reading the codes in the natural numbers

In ℕ a tuple determines its entries. So each number can be read as a variable of `OP a`, in such a way that each coded clause
becomes a clause of `OP a`. A number that is not a code is read as some arbitrary variable.
-/
namespace DepthHierarchy.Arithmetic.Provable
open ProofSystems
variable {V : Type} {var : ℕ → V} {n x y z : ℕ}

theorem pair_injective {x' y' : ℕ} (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  unfold pair at h
  have sum : x + y = x' + y' := by
    rcases Nat.lt_trichotomy (x + y) (x' + y') with lt | eq | lt
    · nlinarith [Nat.mul_self_le_mul_self (Nat.add_one_le_of_lt lt)]
    · exact eq
    · nlinarith [Nat.mul_self_le_mul_self (Nat.add_one_le_of_lt lt)]
  rw [sum] at h
  omega

theorem tuple_injective : Function.Injective (tuple : List ℕ → ℕ)
  | [], [], _ => rfl
  | [], _ :: _, h => (Nat.succ_ne_zero _ h.symm).elim
  | _ :: _, [], h => (Nat.succ_ne_zero _ h).elim
  | _ :: _, _ :: _, h => congrArg₂ _ (pair_injective h).1 (tuple_injective (pair_injective h).2)

noncomputable def entries : ℕ → List ℕ := Function.invFun tuple

@[simp] theorem entries_tuple (l : List ℕ) : entries (tuple l) = l := Function.leftInverse_invFun tuple_injective l

@[simp] theorem entries_pair (l : List ℕ) : entries (pair x (tuple l)) = x :: l := entries_tuple (x :: l)

/-- A number, read as a literal. -/
def readLiteral (var : ℕ → V) (l : ℕ) : Literal V := (var (half l), decide (l ≠ 2 * half l))

theorem read_literal {v : V} {b : Bool} (h : var x = v) : readLiteral var (literal x b) = (v, b) := by
  cases b <;> simp [readLiteral, literal, h]

theorem isTrue_iff (ξ : V → Bool) (l : ℕ) :
    IsTrue (fun v => ξ (var v) = true) l ↔ ξ (readLiteral var l).1 = (readLiteral var l).2 := by
  rw [Bool.eq_iff_iff, readLiteral, decide_eq_true_iff]
  rfl

/-- The triple `C` of numbers is read as the clause `f`. -/
def ReadsAs (var : ℕ → V) (C : Fin 3 → ℕ) (f : Fin 3 → Literal V) : Prop := ∀ j, readLiteral var (C j) = f j

theorem readsAs {f : Fin 3 → Literal V} (h₀ : readLiteral var x = f 0) (h₁ : readLiteral var y = f 1)
    (h₂ : readLiteral var z = f 2) : ReadsAs var ![x, y, z] f
  | 0 => h₀
  | 1 => h₁
  | 2 => h₂

theorem readsAs_unit {l : Literal V} (h : readLiteral var x = l) : ReadsAs var (unitClause x) fun _ => l := readsAs h h h

theorem readsAs_triple {l₀ l₁ l₂ : Literal V} (h₀ : readLiteral var x = l₀) (h₁ : readLiteral var y = l₁)
    (h₂ : readLiteral var z = l₂) : ReadsAs var ![x, y, z] ![l₀, l₁, l₂] := readsAs h₀ h₁ h₂

theorem Split.readsAs {name m : ℕ} {ℓ : ℕ → ℕ} {C} (h : Split name m ℓ C) (e : Fin (m + 1) → V) (ℓ' : Fin m → Literal V)
    (he : ∀ j : Fin (m + 1), var (pair j.val name) = e j) (hℓ : ∀ j : Fin m, readLiteral var (ℓ j) = ℓ' j) :
    ∃ piece, ReadsAs var C (split e ℓ' piece) := by
  obtain rfl | ⟨j, hj, rfl⟩ | rfl := h
  · exact ⟨.first, readsAs_unit (read_literal (he 0))⟩
  · lift j to Fin m using hj
    exact ⟨.step j, readsAs_triple (read_literal (he j.castSucc)) (hℓ j) (read_literal (he j.succ))⟩
  · exact ⟨.last, readsAs_unit (read_literal (he (Fin.last m)))⟩

/-- A way to read the `a`th member of the family `η` as the 3-CNF `τ`. -/
structure Reading (η : Family) (a : ℕ) (τ : ThreeCNF) where
  var : ℕ → τ.Var
  clause : (Fin 3 → ℕ) → τ.Clause
  reads : ∀ C, η.Has a C → ReadsAs var C (τ.lit (clause C))

theorem Reading.nonempty {η : Family} {a : ℕ} {τ : ThreeCNF} (c₀ : τ.Clause) (var : ℕ → τ.Var)
    (h : ∀ C, η.Has a C → ∃ c, ReadsAs var C (τ.lit c)) : Nonempty (Reading η a τ) := by
  have := Nonempty.intro c₀
  choose! clause reads using h
  exact ⟨var, clause, reads⟩

noncomputable def readOrderingVar (a : ℕ) [NeZero a] (v : ℕ) : OP.Var a :=
  match entries v with
  | [x, y] => .precedes (.ofNat _ x) (.ofNat _ y)
  | [j, x, _] => .aux (.ofNat _ x) (.ofNat _ j)
  | _ => .precedes 0 0

theorem reading_orderings (a : ℕ) [NeZero a] : Nonempty (Reading orderings a (OP a)) := by
  refine Reading.nonempty (τ := OP a) (.irreflexive 0) (readOrderingVar a) ?_
  have read (x y : Fin a) (b) : readLiteral (readOrderingVar a) (literal (precedes x.val y.val) b) = (.precedes x y, b) :=
    read_literal (by simp [readOrderingVar, precedes])
  rintro C ⟨x, hx, h⟩
  lift x to Fin a using hx
  obtain rfl | ⟨y, hy, z, hz, rfl⟩ | h := h
  · exact ⟨.irreflexive x, readsAs_unit (read x x _)⟩
  · lift y to Fin a using hy
    lift z to Fin a using hz
    exact ⟨.transitive x y z, readsAs_triple (read x y _) (read y z _) (read x z _)⟩
  · obtain ⟨piece, h⟩ := h.readsAs (var := readOrderingVar a) (.aux x) _ (by simp [readOrderingVar]) fun y => read y x true
    exact ⟨.notMinimal x piece, h⟩

end DepthHierarchy.Arithmetic.Provable
