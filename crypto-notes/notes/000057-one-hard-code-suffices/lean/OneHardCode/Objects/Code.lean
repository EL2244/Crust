import OneHardCode.Objects.Masks
import OneHardCode.Rules.Opening
import OneHardCode.Rules.FixDraw

/-!
# The given code, as the proof uses it

A matrix is the list of its columns here, so that a syndrome is a `codeword`. The codes are indexed by their bits of security.
Steps 1 and 2 use one syndrome for each matrix. Only Step 3 needs many errors for the same matrix.
-/

noncomputable section
namespace OneHardCode
open Complexity Cryptography Filter Fintype

/-- Some random code of length `n` with `r` checks comes with any number of errors of weight at most `w`, whose syndromes look
uniform. The advantage grows with the cube of that number. -/
def HardCode (n r w : ℕ) (ε : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y], ∃ μ : Law ((Fin n → Str r) × (Y → Str n)),
    (∀ p ∈ μ.support, ∀ y, hammingNorm (p.2 y) ≤ w) ∧ SurvivesOpening (card Y ^ 3 * ε) μ codeword

/-- **The code family.** For `k` bits of security there is a code with `O(k)` errors and linearly many checks. The number `2 ^ B` of
checks lies between `k ^ (1 + 1 / C)` and `k ^ C`. -/
def CodeFamily (C : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ B, k ^ (C + 1) ≤ (2 ^ B) ^ C ∧ 2 ^ B ≤ k ^ C ∧ HardCode (2 ^ (B + C)) (2 ^ B) (C * k) (1 / 2 ^ k)

variable {n n' r w : ℕ} {ε : ℝ}

theorem HardCode.mono {ε' : ℝ} (h : HardCode n r w ε) (le : ε ≤ ε') : HardCode n r w ε' :=
  fun Y _ => (h Y).imp fun _ h => ⟨h.1, h.2.mono (by gcongr)⟩

/-- One pseudorandom syndrome is enough, if small circuits compute the matrix and sample the errors from public information. -/
theorem HardCode.of_sampler {P C : Type} [AddCommGroup P] {ζ : Law P} {ω : Law C} {G : P → Fin n → Str r} {e : P → C → Str n}
    {m : ℕ} (hard : Pseudorandom ε (ζ.prod ω) (fun p => p.1) fun p => codeword (G p.1) (e p.1 p.2))
    (sparse : ∀ p ∈ (ζ.prod ω).support, hammingNorm (e p.1 p.2) ≤ w)
    (matrix : Ands G m) (sampler : ∀ c, Ands (fun σ => e σ c) m) (size : n * r * n < m) : HardCode n r w (24 * m ^ 2 * ε) := by
  refine fun Y _ => ⟨(ζ.prod (ω.iid Y)).map fun p => (G p.1, fun y => e p.1 (p.2 y)), fun _ drawn y => ?_, fun opened => ?_⟩
  · rw [Law.mem_support_map] at drawn
    obtain ⟨p, hp, rfl⟩ := drawn
    rw [Law.mem_support_prod, Law.mem_support_pi] at hp
    exact sparse (p.1, p.2 y) (Law.mem_support_prod.2 ⟨hp.1, hp.2 y⟩)
  have syndrome (c : C) : Ands (fun σ => codeword (G σ) (e σ c)) (3 * m) :=
    (matrix.map₂ (sampler c) codeword).mono (by simp; omega)
  have many := hard.iid_of_ands (value := fun σ c => codeword (G σ) (e σ c)) Y syndrome
  refine (many.opening (value := fun σ c => codeword (G σ) (e σ c)) codeword opened G (fun σ _ c => e σ c)
    fun c => matrix.pair (.pi fun y => (sampler (c y)).pair (syndrome (c y)))).mono ?_
  have gates (y : ℕ) : (m + y * (m + 3 * m) + 1) * y * (y * (3 * m) + 1) ≤ y ^ 3 * 24 * m ^ 2 := by
    rcases y.eq_zero_or_pos with rfl | pos
    · simp
    have := Nat.le_mul_of_pos_left m pos
    calc _ ≤ 6 * (y * m) * y * (4 * (y * m)) := by gcongr ?_ * _ * ?_ <;> linarith [(n * r * n).zero_le]
      _ = _ := by ring
  simp only [← mul_assoc (G := ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast gates _) hard.nonneg

/-- Zero columns may be appended. -/
theorem HardCode.longer (h : HardCode n r w ε) (le : n ≤ n') : HardCode n' r w ε := fun Y _ => by
  obtain ⟨μ, sparse, hard⟩ := h Y
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  let pad (V : Type) [AddCommGroup V] : (Fin n → V) →+ (Fin (n + d) → V) :=
    .mk' (Fin.append · 0) fun _ _ => funext fun j => by induction j using Fin.addCases <;> simp
  have syndrome (G : Fin n → Str r) (e : Str n) : codeword (pad _ G) (pad _ e) = codeword G e := by
    simp [pad, codeword_def, Fin.sum_univ_add]
  have weight (e : Str n) : hammingNorm (pad _ e) = hammingNorm e := by
    simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_add]
    simp [pad]
  clear_value pad
  refine ⟨μ.map fun p => (pad _ p.1, fun y => pad _ (p.2 y)), fun _ drawn y => ?_, fun opened => ?_⟩
  · rw [Law.mem_support_map] at drawn
    obtain ⟨p, hp, rfl⟩ := drawn
    exact (weight _).trans_le (sparse p hp y)
  · refine ((hard opened).map fun x => (pad _ x.1, fun y => pad _ (x.2.1 y), x.2.2)).congr ?_ ?_ <;>
      reorder using simp only [opening, syndrome, apply_ite (pad F2), map_zero]

/-- A matrix with one error. -/
theorem HardCode.single (h : HardCode n r w ε) : ∃ μ : Law ((Fin n → Str r) × Str n),
    (∀ p ∈ μ.support, hammingNorm p.2 ≤ w) ∧ Pseudorandom ε μ (fun p => p.1) fun p => codeword p.1 p.2 := by
  obtain ⟨μ, sparse, hard⟩ := h Unit
  refine ⟨μ.map fun p => (p.1, p.2 ()), fun _ drawn => ?_, ?_⟩
  · rw [Law.mem_support_map] at drawn
    obtain ⟨p, hp, rfl⟩ := drawn
    exact sparse p hp ()
  have uniform := law_onto (f := fun U : Unit → Str r => U ()) fun y => ⟨fun _ => y, rfl⟩
  refine (((hard fun _ => false).map fun x => (x.1, x.2.2 ())).congr rfl ?_).mono (by simp)
  exact each% μ fun p _ => law_comp uniform fun U => (p.1, U)

/-- A syndrome is a one-time pad. -/
theorem HardCode.masks (h : HardCode n r w ε) : Masks n r w ε :=
  let ⟨_, sparse, h⟩ := h.single
  h.hides.imp fun _ _ ⟨p, hp, code, eq⟩ => ⟨p.2, sparse p hp, code ▸ eq⟩

theorem CodeFamily.masks {C : ℕ} (code : CodeFamily C) : MaskFamily C := by
  filter_upwards [code, eventually_ge_atTop (2 ^ C)] with k ⟨B, many, few, hard⟩ large
  have le : (2 ^ C) ^ C ≤ (2 ^ B) ^ C :=
    (Nat.pow_le_pow_left large C).trans ((Nat.pow_le_pow_right (C.two_pow_pos.trans_le large) C.le_succ).trans many)
  have : C ≤ B := by
    rcases C.eq_zero_or_pos with rfl | pos
    · exact B.zero_le
    · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_iff_left pos.ne').1 le)
  exact ⟨B, many, few, HardCode.masks (HardCode.longer hard (Nat.pow_le_pow_right two_pos (by omega)))⟩

end OneHardCode
