import LinearLength.Blocks.Shape
import Shared.Complexity.PolyTime

/-!
# Listing the blocks and their unknowns

A block is a pair of a matrix of truncated polynomials and a tuple of counters. It is written down as `O(m)` field
elements, so there are only `2 ^ O(m)` candidates. The blocks are those that can be reached from the identity by
multiplying with generators.
-/

noncomputable section

namespace LinearLength.Blocks
open Complexity Finset Relation Tanner.LargeGirth

variable {F : Type} [Field F] {s : ℕ} {θ : Fin s → F}

/-! ## Writing a block down -/

section
variable {m : ℕ}

/-- A matrix for each of the powers `z ^ 0, …, z ^ m`, and `s` counters. -/
abbrev Entries (F : Type) (s m : ℕ) := (Fin (m + 1) → Matrix (Fin 2) (Fin 2) F) × (Fin s → F)

/-- The coefficients of the matrix of a block, and its counters. -/
def entries (g : group m θ) : Entries F s m := (fun n => coeffs n g, counters g)

theorem entries_injective : (entries : group m θ → _).Injective := fun _ _ same =>
  Tanner.LargeGirth.ext
    (Matrix.ext fun r c => Tanner.Truncated.ext fun n le => congrArg (·.1 ⟨n, Nat.lt_succ_of_le le⟩ r c) same)
    (Prod.mk.inj same).2

/-- The matrices multiply as polynomials in `z`, and the counters add. -/
def product (x y : Entries F s m) : Entries F s m :=
  (fun n => ∑ i ∈ range (n + 1), orZero x.1 i * orZero y.1 (n - i), x.2 + y.2)

theorem entries_mul (g g' : group m θ) : entries (g * g') = product (entries g) (entries g') := by
  refine Prod.ext (funext fun n => ?_) rfl
  calc coeffs n (g * g') = ∑ i ∈ range (n + 1), coeffs i g * coeffs (n - i) g' := by
        ext r c
        simp [coeffs, Matrix.mul_apply, Matrix.sum_apply, Tanner.Truncated.coeff_mul n.is_le, sum_add_distrib]
    _ = _ := sum_congr rfl fun i below => by
        rw [mem_range] at below
        simp [entries, orZero, show i < m + 1 by omega, show n - i < m + 1 by omega]

theorem entries_one : entries (1 : group m θ) = (fun n => if n.val = 0 then 1 else 0, 0) :=
  Prod.ext (funext fun n => coeffs_one n) rfl

theorem entries_steps (i : Fin s) (t : F) : entries (steps m θ i t) =
    (fun n => if n.val = 0 then 1 else if n.val = 1 then t • Z (θ i) else 0, Pi.single i t) := by
  refine Prod.ext (funext fun ⟨n, below⟩ => ?_) rfl
  rw [entries, ← mul_one (steps m θ i t)]
  cases n with
  | zero => exact (coeffs_zero_steps_mul i t 1).trans (coeffs_one 0)
  | succ n => exact (coeffs_succ_steps_mul (Nat.le_of_lt_succ below) i t 1).trans (by simp [coeffs_one])

variable [Fintype F]

/-- The blocks are what can be reached from the identity. -/
theorem reachable_iff (x : Entries F s m) :
    ReflTransGen (fun x y => ∃ i t, product (entries (steps m θ i t)) x = y) (entries (1 : group m θ)) x ↔
      ∃ g : group m θ, entries g = x := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨1, rfl⟩
    | tail _ step ih =>
      obtain ⟨⟨g, rfl⟩, i, t, rfl⟩ := ih, step
      exact ⟨steps m θ i t * g, entries_mul ..⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨word, rfl⟩ := exists_word g
    induction word with
    | nil => exact .refl
    | cons letter word ih => exact ih.tail ⟨letter.1, letter.2, (entries_mul ..).symm⟩

instance [Coded F] : Coded (group m θ) := .comap entries entries_injective

/-- An unknown is written down as its part and the set of its blocks. -/
instance [Coded F] : Coded (blocks θ m).Unknown :=
  .comap (fun v => (v.1.1, (blocks θ m).edgesAt v)) fun v v' same => by
    obtain ⟨g, i, rfl⟩ := exists_unknown_eq v
    obtain ⟨part, around⟩ := Prod.mk.inj same
    have shared : g ∈ (blocks θ m).edgesAt v' := around ▸ Hypergraph.mem_edgesAt.2 ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := Hypergraph.mem_edgesAt.1 shared
    exact congrArg ((blocks θ m).unknown g) part

end

/-! ## The running time -/

universe u

variable [Fintype F] [Coded F] {α : Type u} {e : α → Tree} {m : α → ℕ} {g g' : ∀ a, group (m a) θ} {i : α → Fin s}

@[ptime] theorem ptime_entries (hg : PTime e g) : PTime e fun a => entries (g a) := hg

@[ptime] theorem ptime_product {x y : ∀ a, Entries F s (m a)} (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => product (x a) (y a) := by
  have powers := hx.fst.listed
  unfold product
  ptime

@[ptime] theorem ptime_one (hm : PTime e m) : PTime e fun a => (1 : group (m a) θ) :=
  show PTime e fun a => entries (1 : group (m a) θ) by simp only [entries_one]; ptime

@[ptime] theorem ptime_steps {t : α → F} (hm : PTime e m) (hi : PTime e i) (ht : PTime e t) :
    PTime e fun a => steps (m a) θ (i a) (t a) :=
  show PTime e fun a => entries (steps (m a) θ (i a) (t a)) by simp only [entries_steps]; ptime

@[ptime] theorem ptime_mul (hg : PTime e g) (hg' : PTime e g') : PTime e fun a => g a * g' a :=
  show PTime e fun a => entries (g a * g' a) by simp only [entries_mul]; ptime

@[ptime] theorem ptime_point (h : Fin s → ℕ) (hi : PTime e i) (hg : PTime e g) :
    PTime e fun a => point (m a) θ h (i a) (g a) :=
  (PTime.of_finite fun p : Fin s × (Fin s → F) => p.2 p.1 ^ ∏ k with k ≤ p.1, h k).subst
    (f := fun _ p => p.2 p.1 ^ ∏ k with k ≤ p.1, h k) (hi.pair (ptime_entries hg).snd)

/-- The blocks of an unknown are found by multiplying one of them with the `q` generators of its part. -/
theorem ptime_unknown (hm : PTime e m) (hg : PTime e g) (hi : PTime e i) :
    PTime e fun a => (blocks θ (m a)).unknown (g a) (i a) := by
  classical
  show PTime e fun a => (i a, (blocks θ (m a)).edgesAt ((blocks θ (m a)).unknown (g a) (i a)))
  refine .pair hi (.congr (f := fun a => univ.image fun t => g a * steps (m a) θ (i a) t) (by ptime) fun a => ?_)
  exact (edgesAt_eq ..).trans (map_eq_image ..)

variable (θ) (hm : PTime e m) (small : PBound e fun a => 2 ^ m a)
include hm small

/-- The blocks are listed in time `2 ^ O(m)`. -/
theorem listed_blocks : Listed e fun a => group (m a) θ := by
  classical
  have candidates : Listed e fun a => Entries F s (m a) :=
    .prod (.words (by ptime) (small.mul (.const 2))) (.const _)
  have found : PTime e fun a => (allOf (Entries F s (m a))).filter fun x => ∃ g : group (m a) θ, entries g = x := by
    simp only [← reachable_iff]
    ptime
  exact .of_range (φ := fun _ => entries) (fun _ _ => rfl) found fun a x => by simp

/-- The unknowns are listed by going through the places of every block. -/
theorem listed_unknowns : Listed e fun a => (blocks θ (m a)).Unknown :=
  ((listed_blocks θ hm small).prod (.const (Fin s))).of_surjective (f := fun a p => (blocks θ (m a)).unknown p.1 p.2)
    (ptime_unknown hm.weaken PTime.var.fst PTime.var.snd) fun _ v => Prod.exists.2 (exists_unknown_eq v)

end LinearLength.Blocks
