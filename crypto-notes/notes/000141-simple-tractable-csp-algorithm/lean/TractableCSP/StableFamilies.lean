import TractableCSP.Tables

/-!
# Stable families (Section 4)

An accepting run ends with a *stable* family: a nonempty family that admits no more deletions. Such a family behaves like
a set of solutions. We can condition it on a few variables, which lowers the level, and we can apply an operation to several
families, which does not. In both cases the same move is made on the tables.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

variable {V V' X : Type} {A : V → Type} {A' : V' → Type} {d j k : ℕ} {T U : Finset V} {z : ∀ v, A v}

/-- A family. The paper's Z_T consists of the restrictions to T of the assignments in Z T. The set T may have any size, so
nothing has to be discarded when the level is lowered. -/
abbrev Family (A : V → Type) := Finset V → Set (∀ v, A v)

/-- A stable family of level k, for the primes up to d ≥ 2 (Definition 4.3). Closure under restriction, which the paper
derives, is part of the definition here. -/
structure Stable (d k : ℕ) (Z : Family A) : Prop where
  two_le : 2 ≤ d
  nonempty : (Z ∅).Nonempty
  restrict : ∀ {T U}, T ⊆ U → Z U ⊆ Z T
  /-- Every tuple is fixed, modulo every prime up to d, by a table whose mistakes cancel. -/
  extendable : ∀ T, ∀ z ∈ Z T, ∀ p, p.Prime → p ≤ d →
    ∃ ν : Table p A, ν.Supported T {z} ∧ ∀ U, #U ≤ k → ν.Supported U (Z U)

variable {Z : Family A}

theorem Stable.lower (stable : Stable d k Z) (le : j ≤ k) : Stable d j Z :=
  { stable with
    extendable := fun T z mem p prime small =>
      (stable.extendable T z mem p prime small).imp fun _ h => ⟨h.1, fun U size => h.2 U (size.trans le)⟩ }

/-- **Lemma 4.5.** A stable family is k-consistent: each of its tuples extends to every larger set of at most k variables. -/
theorem Stable.extend (stable : Stable d k Z) (mem : z ∈ Z T) (sub : T ⊆ U) (size : #U ≤ k) : ∃ y ∈ Z U, Agree T y z := by
  obtain ⟨ν, fixes, supported⟩ := stable.extendable T z mem 2 Nat.prime_two stable.two_le
  exact (supported U size).restrict sub z (by rw [fixes.count_eq_one]; decide)

theorem Stable.exists_tuple (stable : Stable d k Z) (size : #U ≤ k) : ∃ y, y ∈ Z U :=
  (stable.extend stable.nonempty.some_mem (empty_subset U) size).imp fun _ h => h.1

theorem Stable.value (stable : Stable d k Z) (mem : z ∈ Z U) {v : V} (hv : v ∈ U) : z ∈ Z {v} :=
  stable.restrict (singleton_subset_iff.2 hv) mem

/-- The union of stable families of the same level is stable. -/
theorem Stable.union {𝒵 : Set (Family A)} (stable : ∀ Z ∈ 𝒵, Stable d k Z) (mem : Z ∈ 𝒵) :
    Stable d k fun T => {z | ∃ Z ∈ 𝒵, z ∈ Z T} where
  two_le := (stable Z mem).two_le
  nonempty := (stable Z mem).nonempty.mono fun _ h => ⟨Z, mem, h⟩
  restrict sub _ := fun ⟨Z, mem, h⟩ => ⟨Z, mem, (stable Z mem).restrict sub h⟩
  extendable := fun T z ⟨Z, mem, h⟩ p prime small => ((stable Z mem).extendable T z h p prime small).imp
    fun _ h => ⟨h.1, fun U size => (h.2 U size).mono fun _ h => ⟨Z, mem, h⟩⟩

/-! ## The move that costs -/

/-- The family conditioned on the tuple z on T. -/
def Family.condition (Z : Family A) (T : Finset V) (z : ∀ v, A v) : Family A := fun U => {y ∈ Z (T ∪ U) | Agree T y z}

theorem Stable.condition_subset (stable : Stable d k Z) (U : Finset V) : Z.condition T z U ⊆ Z U :=
  fun _ h => stable.restrict subset_union_right h.1

/-- **Lemma 4.6.** Conditioning on a tuple on T lowers the level by the size of T. -/
theorem Stable.condition (stable : Stable d k Z) (mem : z ∈ Z T) (level : j + #T ≤ k) : Stable d j (Z.condition T z) where
  two_le := stable.two_le
  nonempty := ⟨z, by rwa [union_empty], .rfl⟩
  restrict sub _ h := ⟨stable.restrict (union_subset_union_right sub) h.1, h.2⟩
  extendable := by
    intro W y ⟨mem, agree⟩ p prime small
    -- Take a table that fixes y and z together. This is why the algorithm tests every partial solution.
    obtain ⟨ν, fixes, supported⟩ := stable.extendable (T ∪ W) y mem p prime small
    have fixes_z : ν.Supported T {z} := fun x nonzero => by
      obtain ⟨_, rfl, h⟩ := fixes.restrict subset_union_left x nonzero
      exact ⟨z, rfl, agree.symm.trans h⟩
    -- Discard its rows that do not contain z.
    exact ⟨ν.keep fixes_z, (fixes.keep fixes_z subset_union_left subset_union_right).mono fun _ h => h.1,
      fun U size => (supported (T ∪ U) ((card_union_le T U).trans (by omega))).keep fixes_z subset_union_left
        subset_union_right⟩

/-! ## The move that is free -/

/-- The image of several families. The new variable u applies f u to their values at the old variable σ u. -/
def Family.image (σ : V' → V) (f : ∀ u, (X → A (σ u)) → A' u) (Z : X → Family A) : Family A' :=
  fun T => (fun z u => f u fun i => z i (σ u)) '' {z : X → ∀ v, A v | ∀ i, z i ∈ Z i (T.image σ)}

/-- **Lemma 4.7.** An image of stable families is stable, at the same level. -/
theorem Stable.image [Finite X] {Z : X → Family A} (two_le : 2 ≤ d) (stable : ∀ i, Stable d k (Z i)) (σ : V' → V)
    (f : ∀ u, (X → A (σ u)) → A' u) : Stable d k (Family.image σ f Z) where
  two_le := two_le
  nonempty := ⟨_, fun i => (stable i).nonempty.some, fun i => by simpa using (stable i).nonempty.some_mem, rfl⟩
  restrict sub := Set.image_mono fun _ h i => (stable i).restrict (image_subset_image sub) (h i)
  extendable := by
    rintro T _ ⟨z, mem, rfl⟩ p prime small
    have := Fintype.ofFinite X
    -- Fix each argument by a table, and apply f to all choices of one row from each.
    choose ν fixes supported using fun i => (stable i).extendable _ _ (mem i) p prime small
    let F (x : ∀ v, X → A v) (u : V') := f u (x (σ u))
    have depends (U : Finset V') (x y) (h : Agree (U.image σ) x y) : Agree U (F x) (F y) :=
      fun u hu => congrArg (f u) (h _ (mem_image_of_mem σ hu))
    refine ⟨(Table.pi ν).map F, ((Table.Supported.pi fixes).map (depends T)).mono ?_, fun U size =>
      ((Table.Supported.pi fun i => supported i _ (card_image_le.trans size)).map (depends U)).mono ?_⟩
    · rintro _ ⟨x, same, rfl⟩
      exact funext fun u => congrArg (f u) (funext fun i => congrFun (same i) (σ u))
    · rintro _ ⟨x, mem, rfl⟩
      exact ⟨fun i v => x v i, mem, rfl⟩

variable {B : V → Type}

/-- The image f(Z¹, …, Zⁿ) on the same variables. -/
def Family.combine (f : ∀ v, (X → A v) → B v) (Z : X → Family A) : Family B :=
  fun T => (fun z v => f v fun i => z i v) '' {z : X → ∀ v, A v | ∀ i, z i ∈ Z i T}

theorem Stable.combine [Finite X] {Z : X → Family A} (two_le : 2 ≤ d) (stable : ∀ i, Stable d k (Z i))
    (f : ∀ v, (X → A v) → B v) : Stable d k (Family.combine f Z) := by
  have same : Family.combine f Z = Family.image id f Z := funext fun T => by simp [Family.image, Family.combine]
  exact same ▸ Stable.image two_le stable id f

/-- The image f(Z) of one family. -/
def Family.map (Z : Family A) (f : ∀ v, A v → B v) : Family B := fun T => (fun z v => f v (z v)) '' Z T

theorem Stable.map (stable : Stable d k Z) (f : ∀ v, A v → B v) : Stable d k (Z.map f) := by
  have same : Z.map f = Family.combine (fun v x => f v (x ())) fun _ => Z := funext fun T => Set.ext fun y =>
    ⟨fun ⟨z, mem, h⟩ => ⟨fun _ => z, fun _ => mem, h⟩, fun ⟨z, mem, h⟩ => ⟨z (), mem (), h⟩⟩
  exact same ▸ Stable.combine stable.two_le (fun _ => stable) _

end TractableCSP
