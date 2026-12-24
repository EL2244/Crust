import QuantumIdealCipher.Oracles.Soundness.Embedding

/-! # The compressed oracle on sets of entries

A state of the compressed oracle is a function on sets of entries. To avoid square roots, the amplitude of a set with
`k` entries is multiplied by `M^(k/2)`, where `M` is the number of possible answers.

A query at `z` acts on blocks. A block consists of a set `J` with no entry at `z` and its extensions by one entry at
`z`. The query is Zhandry's product `C P C` (`respond`), for functions and, in a variant of Unruh's oracle, for
permutations. -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset
open scoped BigOperators

/-! ## One block -/

section Block
variable {A : Type} [Fintype A] (x y : Option A → ℂ)

/-- The amplitude of the uniform superposition of all answers. -/
def average : ℂ := 𝔼 a, x (some a)

/-- The compression operator, which exchanges "no entry" with the uniform superposition of all answers. -/
def reflect : Option A → ℂ
  | none => average x
  | some a => x (some a) - average x + x none

theorem reflect_sub : reflect (fun c => x c - y c) = fun c => reflect x c - reflect y c := by
  ext (_ | a) <;> simp only [reflect, average, expect_sub_distrib]
  ring

theorem reflect_zero : reflect (A := A) (fun _ => 0) = fun _ => 0 := by
  ext (_ | _) <;> simp [reflect, average]

theorem reflect_reflect [Nonempty A] : reflect (reflect x) = x := by
  ext (_ | a) <;> simp [reflect, average, expect_add_distrib, expect_sub_distrib]

end Block

open Classical
variable {σ : Shape} {V α : Type} {s : ℕ} {z : Point σ V} {I J : Finset (Entry σ V)}

/-! ## The blocks of a query point -/

/-- The members of the block of `J`. -/
def extended (z : Point σ V) (J : Finset (Entry σ V)) : Option (σ.Block V) → Finset (Entry σ V)
  | none => J
  | some a => insert (z.entry a) J

theorem card_extended (z : Point σ V) (J : Finset (Entry σ V)) :
    ∀ c, J.card ≤ (extended z J c).card ∧ (extended z J c).card ≤ J.card + 1
  | none => ⟨le_rfl, Nat.le_succ _⟩
  | some _ => ⟨card_le_card (subset_insert _ _), card_insert_le _ _⟩

/-- `I` belongs to a block that fits in a table with `s` cells. -/
def InBlock (s : ℕ) (z : Point σ V) (I : Finset (Entry σ V)) : Prop :=
  ∃ J c, Unmatched z J ∧ J.card < s ∧ I = extended z J c

/-- The blocks are disjoint. -/
theorem extended_injective {J' : Finset (Entry σ V)} {c c' : Option (σ.Block V)} (hJ : Unmatched z J)
    (hJ' : Unmatched z J') (h : extended z J c = extended z J' c') : J = J' ∧ c = c' := by
  have base {J} (c) (hJ : Unmatched z J) : (extended z J c).filter (¬ ·.Matches z) = J := by
    cases c <;> simp [extended, filter_insert, z.entry_matches] <;> exact hJ
  have answer {J} (c a) (hJ : Unmatched z J) : z.entry a ∈ extended z J c ↔ c = some a := by
    cases c <;> simp [extended, hJ.notMem, z.entry_injective.eq_iff, eq_comm]
  refine ⟨?_, Option.ext fun a => ?_⟩
  · rw [← base c hJ, h, base c' hJ']
  · rw [← answer c a hJ, h, answer c' a hJ']

/-- The function that is given by `g` on the blocks and by `rest` elsewhere. -/
def blockwise (s : ℕ) (z : Point σ V) (g : Finset (Entry σ V) → Option (σ.Block V) → α) (rest : Finset (Entry σ V) → α)
    (I : Finset (Entry σ V)) : α :=
  if h : InBlock s z I then g h.choose h.choose_spec.choose else rest I

theorem blockwise_extended (hJ : Unmatched z J) (fits : J.card < s) (g : Finset (Entry σ V) → Option (σ.Block V) → α)
    (rest c) : blockwise s z g rest (extended z J c) = g J c := by
  have block : InBlock s z (extended z J c) := ⟨J, c, hJ, fits, rfl⟩
  obtain ⟨hJ', -, eq⟩ := block.choose_spec.choose_spec
  obtain ⟨sameBase, sameAnswer⟩ := extended_injective hJ hJ' eq
  rw [blockwise, dite_eq_left block]
  exact (congrArg₂ g sameBase sameAnswer).symm

theorem blockwise_outside (h : ¬ InBlock s z I) (g : Finset (Entry σ V) → Option (σ.Block V) → α) (rest) :
    blockwise s z g rest I = rest I :=
  dite_eq_right h

/-- The answer that a set has at `z`, or zero. -/
def lookup [Zero V] (s : ℕ) (z : Point σ V) : Finset (Entry σ V) → σ.Block V := blockwise s z (fun _ c => c.getD 0) 0

variable [Fintype V]

/-- The blocks contain all small databases. -/
theorem IsDatabase.inBlock (h : IsDatabase I) (fits : I.card < s) : InBlock s z I := by
  obtain ⟨O, hO⟩ := h
  have unmatched : Unmatched z (I.erase (O.entryAt z)) :=
    fun e he hz => ne_of_mem_erase he (O.eq_entryAt (mem_containing.1 hO e (mem_of_mem_erase he)) hz)
  by_cases mem : O.entryAt z ∈ I
  · exact ⟨_, some (O.answer z), unmatched, card_erase_le.trans_lt fits, (insert_erase mem).symm⟩
  · exact ⟨_, none, unmatched, card_erase_le.trans_lt fits, (erase_eq_of_notMem mem).symm⟩

/-! ## A query -/

/-- The compression operator at `z`. -/
def compress (s : ℕ) (z : Point σ V) (φ : Finset (Entry σ V) → ℂ) : Finset (Entry σ V) → ℂ :=
  blockwise s z (fun J => reflect fun c => φ (extended z J c)) φ

/-- The compressed oracle: decompress at `z`, add the answer to the response register, and compress. -/
def respond [AddCommGroup V] (s : ℕ) (z : Point σ V) (φ : σ.Block V → Finset (Entry σ V) → ℂ) (y : σ.Block V) :
    Finset (Entry σ V) → ℂ :=
  compress s z fun I => compress s z (φ (y + lookup s z I)) I

theorem compress_extended (hJ : Unmatched z J) (fits : J.card < s) (φ : Finset (Entry σ V) → ℂ) (c) :
    compress s z φ (extended z J c) = reflect (fun c => φ (extended z J c)) c :=
  blockwise_extended hJ fits _ _ c

theorem compress_outside (h : ¬ InBlock s z I) (φ : Finset (Entry σ V) → ℂ) : compress s z φ I = φ I := dite_eq_right h

theorem compress_sub (φ χ : Finset (Entry σ V) → ℂ) : compress s z (φ - χ) = compress s z φ - compress s z χ := by
  ext I
  by_cases block : InBlock s z I
  · obtain ⟨J, c, hJ, fits, rfl⟩ := block
    simp only [Pi.sub_apply, compress_extended hJ fits, reflect_sub]
  · simp only [Pi.sub_apply, compress_outside block]

theorem compress_compress [Nonempty V] (φ : Finset (Entry σ V) → ℂ) : compress s z (compress s z φ) = φ := by
  ext I
  by_cases block : InBlock s z I
  · obtain ⟨J, c, hJ, fits, rfl⟩ := block
    simp only [compress_extended hJ fits, reflect_reflect]
  · simp only [compress_outside block]

/-- A query adds at most one entry. -/
theorem respond_eq_zero [AddCommGroup V] {φ : σ.Block V → Finset (Entry σ V) → ℂ} {k : ℕ}
    (small : ∀ y I, k < I.card → φ y I = 0) (y : σ.Block V) (large : k + 1 < I.card) : respond s z φ y I = 0 := by
  by_cases block : InBlock s z I
  · obtain ⟨J, c, hJ, fits, rfl⟩ := block
    have zero (y c') : φ y (extended z J c') = 0 := by
      have upper := (card_extended z J c).2
      have lower := (card_extended z J c').1
      exact small y _ (by omega)
    simp only [respond, compress_extended hJ fits, zero, reflect_zero]
  · rw [respond, compress_outside block, compress_outside block, small _ I (by omega)]

end QuantumIdealCipher.Compressed
