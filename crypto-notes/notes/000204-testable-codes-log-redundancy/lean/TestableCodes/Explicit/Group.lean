import Shared.Complexity.PolyTime
import TestableCodes.Construction.Windows

/-!
# Computing in the group

An element of `G` is written as the table of its entries, and these tables multiply like matrices. If `ν` is logarithmic
in the length of the input, then there are only polynomially many tables. The group is listed by finding those that can
be reached from the identity by steps.
-/

noncomputable section

namespace TestableCodes
open Complexity Finset Tanner.Twists.Periodic

/-- The elements of a fixed finite set may be written in any way, for instance by numbering them. -/
abbrev numbered (I : Type) [Finite I] : Coded I := .comap (Finite.equivFin I) (Equiv.injective _)

instance : Coded WindowType := numbered _

/-! ## Tables of entries -/

/-- The entries of a periodic matrix, by row and height. -/
abbrev Table (F : Type) (ν : ℕ) := ZMod 3 × Fin (3 * ν + 1) → F

section
variable {F : Type} [Field F] {ν : ℕ}

/-- The table of an element of `G`. -/
def table (g : G F ν) : Table F ν := fun p => (mat g).entry p.1 p.2

def Table.lookUp (T : Table F ν) (row : ZMod 3) (height : ℕ) : F :=
  if h : height < 3 * ν + 1 then T (row, ⟨height, h⟩) else 0

/-- The product of two periodic matrices, in terms of their tables. -/
def Table.product (T T' : Table F ν) : Table F ν := fun p =>
  ∑ i ∈ range (p.2.val + 1), T.lookUp p.1 i * T'.lookUp (p.1 + i) (p.2.val - i)

theorem lookUp_table (g : G F ν) (row : ZMod 3) (height : ℕ) :
    (table g).lookUp row height = (mat g).entry row height := by
  unfold Table.lookUp
  split_ifs
  exacts [rfl, (entry_of_lt (by omega)).symm]

theorem table_injective : Function.Injective (table : G F ν → _) := fun g g' same =>
  mat_injective (Tanner.Twists.Periodic.ext fun row height _ => by rw [← lookUp_table, same, lookUp_table])

theorem table_mul (g h : G F ν) : table (g * h) = (table g).product (table h) := funext fun p => by
  simp only [Table.product, lookUp_table]
  rw [table, map_mul, entry_mul (by omega)]

theorem table_heis (k : ZMod 3) (x : Fin 3 → F) : table (heis k x : G F ν) = fun p =>
    (if p.2.val = 0 then 1 else 0) + (if p.1 = k ∧ p.2.val = 1 then x 0 else 0) +
      (if p.1 = k + 1 ∧ p.2.val = 1 then x 1 else 0) + if p.1 = k ∧ p.2.val = 2 then x 2 else 0 := funext fun p => by
  simp only [table, mat_heis, entry_add, entry_one, entry_single (Nat.le_of_lt_succ p.2.2)]

/-- The tables of `G` are those that can be reached from the identity `u 0 0` by steps. -/
theorem reachable_iff (T : Table F ν) :
    Relation.ReflTransGen (fun T T' : Table F ν => ∃ i x, T.product (table (u i x)) = T') (table (u 0 0)) T ↔
      ∃ g, table g = T := by
  constructor
  · intro walk
    induction walk with
    | refl => exact ⟨_, rfl⟩
    | tail _ last ih =>
      obtain ⟨g, rfl⟩ := ih
      obtain ⟨i, x, rfl⟩ := last
      exact ⟨_, table_mul g _⟩
  · rintro ⟨g, rfl⟩
    induction g using G.induction with
    | one => rw [u_zero]
    | step g i x ih => exact ih.tail ⟨i, x, (table_mul g _).symm⟩

instance [Coded F] : Coded (G F ν) := .comap table table_injective

end

/-! ## The operations take polynomial time -/

variable {F α : Type} [Field F] [Fintype F] [Coded F] {e : α → Complexity.Tree} {ν : α → ℕ} {g h : ∀ a, G F (ν a)}

theorem ptime_table (hg : PTime e g) : PTime e fun a => table (g a) := hg

theorem ptime_of_table {T : ∀ a, Table F (ν a)} (eq : ∀ a, table (g a) = T a) (hT : PTime e T) : PTime e g :=
  PTime.congr (g := fun a => table (g a)) hT eq

theorem ptime_product {T T' : ∀ a, Table F (ν a)} (hν : PTime e ν) (hT : PTime e T) (hT' : PTime e T') :
    PTime e fun a => (T a).product (T' a) := by
  unfold Table.product Table.lookUp
  ptime

theorem ptime_mul (hν : PTime e ν) (hg : PTime e g) (hh : PTime e h) : PTime e fun a => g a * h a :=
  ptime_of_table (fun _ => table_mul ..) (ptime_product hν (ptime_table hg) (ptime_table hh))

theorem ptime_heis {k : α → ZMod 3} {x : α → Fin 3 → F} (hν : PTime e ν) (hk : PTime e k) (hx : PTime e x) :
    PTime e fun a => (heis (k a) (x a) : G F (ν a)) :=
  ptime_of_table (fun _ => table_heis ..) (by ptime)

theorem ptime_u {i : α → ZMod 3} {x : α → F} (hν : PTime e ν) (hi : PTime e i) (hx : PTime e x) :
    PTime e fun a => (u (i a) (x a) : G F (ν a)) :=
  (ptime_heis (k := fun a => i a - 1) hν (by ptime) (.constCases (fun x => .const ![x, 0, 0]) hx)).congr fun a => by
    rw [← u_add_one, sub_add_cancel]

theorem ptime_smul (τ : Torus F) (hν : PTime e ν) (hg : PTime e g) : PTime e fun a => τ • g a := by
  obtain ⟨factor, hfactor⟩ : ∃ factor : ZMod 3 → ZMod 3 → F, ∀ a b, root a b τ = factor a b := ⟨_, fun _ _ => rfl⟩
  have scaled {T : ∀ a, Table F (ν a)} (hT : PTime e T) : PTime e fun a p => factor p.1 (p.1 + p.2.val) * T a p := by
    ptime
  exact ptime_of_table (fun a => funext fun p => by rw [table, mat_smul, entry_conjugate, hfactor]; rfl)
    (scaled (ptime_table hg))

theorem ptime_point {t : α → WindowType} {x : α → Fin 3 → F} (hν : PTime e ν) (ht : PTime e t) (hg : PTime e g)
    (hx : PTime e x) : PTime e fun a => (t a).point (g a) (x a) := by
  have fixed (t : WindowType) (x : Fin 3 → F) : PTime e fun a => t.point (g a) x := by
    cases t <;> simp only [WindowType.point, heis_inv]
    · exact ptime_mul hν hg (ptime_heis hν (.const _) (.const _))
    · exact ptime_mul hν (ptime_heis hν (.const _) (.const _)) hg
    · exact ptime_mul hν (ptime_mul hν (ptime_u hν (.const _) (.const _)) hg) (ptime_u hν (.const _) (.const _))
  have fixedType (t : WindowType) := PTime.constCases (fixed t) hx
  exact PTime.constCases fixedType ht

/-- **The group can be listed** in time polynomial in `2 ^ ν`. -/
theorem listed_group (hν : PTime e ν) (small : PBound e fun a => 2 ^ ν a) : Listed e fun a => G F (ν a) := by
  classical
  have tables : Listed e fun a => Table F (ν a) := .tables (by ptime) (((small.pow 9).mul (.const 8)).of_le fun a =>
    le_of_eq (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring))
  have member : PDec (Complexity.ext e fun a => Table F (ν a)) fun p => ∃ g, table g = p.2 :=
    .congr (by ptime [ptime_product, ptime_table, ptime_u]) fun p => (reachable_iff p.2).symm
  exact .of_range (φ := fun _ => table) (l := fun a => (allOf (Table F (ν a))).filter fun T => ∃ g, table g = T)
    (fun _ _ => rfl) (PTime.filter tables (.decide member)) (by simp)

end TestableCodes
