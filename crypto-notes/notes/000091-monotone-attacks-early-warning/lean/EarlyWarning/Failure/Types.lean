import EarlyWarning.Background.Parameters

/-!
# The types of the entries

An entry is correct, erased or incorrect, and whether the recipient recovers the secret depends only on these types.
-/

noncomputable section
namespace EarlyWarning.Failure
open Finset

inductive EntryType
  | correct | erased | incorrect
deriving DecidableEq

instance : Fintype EntryType := ⟨{.correct, .erased, .incorrect}, fun τ => by cases τ <;> simp⟩

theorem sum_entryType (φ : EntryType → ℝ) : ∑ τ, φ τ = φ .correct + (φ .erased + φ .incorrect) := by
  rw [show (univ : Finset EntryType) = {.correct, .erased, .incorrect} from rfl]
  simp

/-- The type of an entry that should be `c`, when its noise is `x`. -/
def typeOf (c x : 𝔽) : EntryType := if x = 0 then .correct else if (c + x).val < M then .incorrect else .erased

@[simp] theorem typeOf_zero (c : 𝔽) : typeOf c 0 = .correct := ite_eq_left rfl

@[simp] theorem typeOf_eq_correct {c x : 𝔽} : typeOf c x = .correct ↔ x = 0 := by
  unfold typeOf
  split_ifs <;> simp [*]

/-! ## Decoding -/

/-- The correct entries outnumber the incorrect ones by at least `K`. The array is given column by column. -/
def Decodable (types : Fin J → Fin J → EntryType) : Prop :=
  #{x : Fin J × Fin J | types x.2 x.1 = .incorrect} + K ≤ #{x : Fin J × Fin J | types x.2 x.1 = .correct}

theorem encode_val_lt (P : Secret) (i j : Fin J) : (encode P i j).val < M :=
  ((ZMod.val_natCast _ _).trans_le (Nat.mod_le _ _)).trans_lt (ZMod.val_lt _)

theorem fits_iff_decodable (P : Secret) (noise : Entries) :
    Fits P (fun i j => encode P i j + noise i j) ↔ Decodable fun j i => typeOf (encode P i j) (noise i j) := by
  have entry {c : 𝔽} (hc : c.val < M) (x : 𝔽) :
      2 * (if (c + x).val < M ∧ c ≠ c + x then 1 else 0) + (if typeOf c x = .correct then 1 else 0) =
        (if (c + x).val < M then 1 else 0) + if typeOf c x = .incorrect then 1 else 0 := by
    by_cases zero : x = 0
    · simp [zero, hc]
    · by_cases kept : (c + x).val < M <;> simp [typeOf, zero, kept]
  have total := sum_congr (rfl : univ = univ) fun (x : Fin J × Fin J) _ => entry (encode_val_lt P x.1 x.2) (noise x.1 x.2)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter, ← card_filter, ← card_filter] at total
  simp only [Fits, Decodable, filter_filter]
  omega

/-! ## The distribution of a type -/

theorem pr_val_lt : ((unif 𝔽).pr fun x => x.val < M) = M / q := by
  have val {a : ℕ} (h : a < M) : (a : 𝔽).val = a := ZMod.val_cast_of_lt (h.trans (by norm_num [M_eq, q_eq]))
  have : #{x : 𝔽 | x.val < M} = #(range M) :=
    card_nbij' ZMod.val Nat.cast (fun x hx => mem_range.2 (mem_filter.1 hx).2)
      (fun a ha => mem_filter.2 ⟨mem_univ _, (val (mem_range.1 ha)).trans_lt (mem_range.1 ha)⟩)
      (fun x _ => ZMod.natCast_zmod_val x) fun a ha => val (mem_range.1 ha)
  rw [pr_unif, this, card_range, card_field]

/-- One value of the noise leaves the entry correct, `q - M` values erase it, and `M - 1` make it incorrect. -/
theorem ex_typeOf {c : 𝔽} (hc : c.val < M) (φ : EntryType → ℝ) :
    ((unif 𝔽).ex fun x => φ (typeOf c x)) = (φ .correct + (q - M) * φ .erased + (M - 1) * φ .incorrect) / q := by
  have split (x : 𝔽) : φ (typeOf c x) =
      (if (c + x).val < M then φ .incorrect else φ .erased) + if x = 0 then φ .correct - φ .incorrect else 0 := by
    by_cases zero : x = 0
    · simp [zero, hc]
    · simp [typeOf, zero, apply_ite φ]
  rw [Law.ex_congr _ split, Law.ex_add, Law.ex_ite, Law.ex_ite, pr_unif_comp (law_add_left c) fun x => x.val < M, pr_val_lt,
    pr_unif_eq, card_field]
  simp only [q_eq]
  push_cast
  ring

/-- The probability that an entry is correct, to six places. -/
def p : ℝ := 0.105417

/-- The probability of each type, if the noise is zero with probability `p` and otherwise uniform among the nonzero
values. -/
def EntryType.chance : EntryType → ℝ
  | .correct => p
  | .erased => (1 - p) * (q - M) / (q - 1)
  | .incorrect => (1 - p) * (M - 1) / (q - 1)

theorem EntryType.chance_pos (τ : EntryType) : 0 < τ.chance := by cases τ <;> norm_num [chance, p, q_eq, M_eq]

/-- The distribution with which the entries are compared. -/
def ν : Law EntryType :=
  .ofMass EntryType.chance (fun τ => τ.chance_pos.le) (by norm_num [sum_entryType, EntryType.chance, p, q_eq, M_eq])

@[simp] theorem mass_ν (τ : EntryType) : ν.mass τ = τ.chance := Law.mass_ofMass ..

theorem mem_support_ν (τ : EntryType) : τ ∈ ν.support := Law.mem_support_iff_pos.2 (mass_ν τ ▸ τ.chance_pos)

end EarlyWarning.Failure
