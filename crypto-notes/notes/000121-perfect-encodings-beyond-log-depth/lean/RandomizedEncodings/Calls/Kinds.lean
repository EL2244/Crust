import RandomizedEncodings.Calls.Encoding

/-! # The kinds of calls: lookups, labels, polynomials and shifts -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset
open scoped Pointwise

variable {Y ι α : Type}

/-- A call with one result is the set of predicates from which the encoder may choose. -/
abbrev Call (Y : Type) : Type := Set (Y → F2)

/-- A list of such calls. -/
def calls (C : ι → Call Y) : Functionality Y ι := {a | ∀ i, (fun y => a y i) ∈ C i}

/-- In a lookup the encoder chooses any function of the address. -/
def lookup (address : Y → α) : Call Y := {f | f.FactorsThrough address}

/-- A label of `ψ` is a lookup with the address `ψ`. -/
abbrev label (ψ : Y → F2) : Call Y := lookup ψ

/-- A key for `ψ` is a list of labels of `ψ`, indexed by `ι`. -/
abbrev key (ι : Type) (ψ : Y → F2) : Functionality Y ι := calls fun _ => label ψ

/-- In a polynomial call the encoder chooses a polynomial of degree at most `d` in the `v i`. -/
def polynomial {N : Type} (v : N → Y → F2) (d : ℕ) : Call Y := {f | HasDegreeLEIn (fun y i => v i y) f d}

/-- The paper's `Lookup_b(q)`: one lookup for each list of `b` symbols. -/
abbrev allLookups {Ω : Type} (q : Ω → Y → F2) (b : ℕ) : Functionality Y (Fin b → Ω) :=
  calls fun ω => lookup fun y l => q (ω l) y

/-- **Definition 8.8.** Shift calls, indexed by `J`, at the address `τ`. For each call the encoder chooses tables
`z l`, and the result `σ` is a fixed combination of their entries at `s σ + τ`. -/
def shifts (J : Type) {P S W : Type} [Fintype W] (τ : Y → P → F2) (s : S → P → F2) (γ : S → W → F2) :
    Functionality Y (J × S) :=
  {a | ∃ z : J → W → (P → F2) → F2, ∀ y j σ, a y (j, σ) = ∑ l, γ σ l * z j l (s σ + τ y)}

/-- The labels of members of `S`. -/
def labelsOf (S : Set (Y → F2)) : Set (Call Y) := label '' S

/-- The lookups of arity at most `ℓ` whose address bits are members of `S`. -/
def lookupsOf (ℓ : ℕ) (S : Set (Y → F2)) : Set (Call Y) :=
  {C | ∃ (P : Type) (_ : Finite P) (ψ : P → Y → F2), Nat.card P ≤ ℓ ∧ (∀ l, ψ l ∈ S) ∧ C = lookup fun y l => ψ l y}

/-- The sums of at most `t` members of `S`. -/
abbrev sumsOf (t : ℕ) (S : Set (Y → F2)) : Set (Y → F2) := t • insert 0 S

/-- `A` has an encoding by at most `n` calls of the kind `𝒞`, with encoder depth `T` and decoder depth `D`. -/
def EncodedBy (A : Functionality Y ι) (𝒞 : Set (Call Y)) (n T D : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (C : κ → Call Y), Nat.card κ ≤ n ∧ (∀ j, C j ∈ 𝒞) ∧ Encodes A (calls C) T D

/-- **Definition 11.1.** A link from `ψ` to `S`: some batch of at most `2 ^ ϰ` labels of `ψ` has an encoding by labels
of members of `S`, at the rate `ρ` and in depth `ϰ`. -/
def Link (ϰ ρ : ℕ) (ψ : Y → F2) (S : Set (Y → F2)) : Prop :=
  ∃ B, 1 ≤ B ∧ B ≤ 2 ^ ϰ ∧ EncodedBy (key (Fin B) ψ) (labelsOf S) (ρ * B) ϰ ϰ

/-! ## Short sums -/

theorem sumsOf_mono {t t' : ℕ} {S S' : Set (Y → F2)} (ht : t ≤ t') (hS : S ⊆ S') : sumsOf t S ⊆ sumsOf t' S' :=
  Set.nsmul_subset_nsmul (Set.insert_subset_insert hS) (Set.mem_insert 0 S') ht

theorem sum_mem_sumsOf {t : ℕ} {S : Set (Y → F2)} {s : Finset ι} {ψ : ι → Y → F2} (hs : #s ≤ t)
    (hψ : ∀ l ∈ s, ψ l ∈ S) : (fun y => ∑ l ∈ s, ψ l y) ∈ sumsOf t S := by
  refine sumsOf_mono hs subset_rfl ?_
  rw [← sum_fn, sumsOf, ← sum_const]
  exact Set.finsetSum_mem_finsetSum s _ ψ fun l hl => .inr (hψ l hl)

theorem sumsOf_subset {t : ℕ} {S : Set (Y → F2)} {U : Submodule F2 (Y → F2)} (h : S ⊆ U) : sumsOf t S ⊆ U :=
  AddSubmonoid.nsmul_subset (S := U.toAddSubmonoid) (Set.insert_subset U.zero_mem h)

/-! ## The table of a lookup -/

theorem comp_mem_lookup (address : Y → α) (T : α → F2) : (fun y => T (address y)) ∈ lookup address :=
  fun _ _ h => congrArg T h

theorem const_mem_lookup (address : Y → α) (c : F2) : (fun _ => c) ∈ lookup address := fun _ _ _ => rfl

/-- The table of `f`, with zeros at the addresses that never occur. -/
def table (address : Y → α) (f : Y → F2) : α → F2 := Function.extend address f 0

theorem table_apply {address : Y → α} {f : Y → F2} (hf : f ∈ lookup address) (y : Y) :
    table address f (address y) = f y := Function.FactorsThrough.extend_apply hf 0 y

/-- Each entry of the table is one of the things that an encoder reads. -/
theorem HasDepth.table {X : Type} {S : Set (X → F2)} {d : ℕ} {f : X → Y → F2} (address : Y → α)
    (hf : ∀ y, HasDepth S d fun x => f x y) (t : α) : HasDepth S d fun x => table address (f x) t := by
  by_cases h : ∃ y, address y = t
  · exact (hf h.choose).congr fun _ => dite_eq_left h
  · exact (const 0).congr fun _ => dite_eq_right h

/-- The coefficient `α` of the label `f = α ψ + β`. -/
def slope (ψ f : Y → F2) : F2 := table ψ f 0 + table ψ f 1

theorem label_eq {ψ f : Y → F2} (hf : f ∈ label ψ) (y : Y) : f y = slope ψ f * ψ y + table ψ f 0 := by
  rw [← table_apply hf y, F2.apply_eq (table ψ f) (ψ y), slope, add_comm]

theorem HasDepth.slope {X : Type} {S : Set (X → F2)} {d : ℕ} {f : X → Y → F2} (ψ : Y → F2)
    (hf : ∀ y, HasDepth S d fun x => f x y) : HasDepth S (d + 1) fun x => slope ψ (f x) :=
  (HasDepth.table ψ hf 0).add (HasDepth.table ψ hf 1)

end RandomizedEncodings
