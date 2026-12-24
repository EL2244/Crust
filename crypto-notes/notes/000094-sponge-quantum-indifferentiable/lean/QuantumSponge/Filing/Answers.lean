import QuantumSponge.Filing.Tables
import QuantumSponge.Filing.Fibres

/-! # Most answers cause no accident

A fresh answer matches one of the inner parts on file with a probability of about τ = (t + 4) / 2^c. -/

noncomputable section
namespace QuantumSponge
open Finset Shared.Quantum

def tau (G : Type) [Fintype G] (t : ℕ) : ℝ := (t + 4) / Fintype.card G

/-- The range in which the estimates are made: the outer part has at least 8 bits, and τ ≤ 1/72. -/
structure SmallLoad (X G : Type) [Fintype X] [Fintype G] (t : ℕ) : Prop where
  rate : 256 * Fintype.card G ≤ Fintype.card X
  size : 72 * (t + 4) ≤ Fintype.card G

variable {Φ Z M Ω X G : Type} [Fintype X] [Fintype G] {t : ℕ}

theorem tau_nonneg : 0 ≤ tau G t := by unfold tau; positivity

theorem tau_mono {s : ℕ} (h : s ≤ t) : tau G s ≤ tau G t := by unfold tau; gcongr

theorem SmallLoad.mono {s : ℕ} (small : SmallLoad X G t) (h : s ≤ t) : SmallLoad X G s := ⟨small.rate, by have := small.size; omega⟩

theorem SmallLoad.card_pos (small : SmallLoad X G t) : (0 : ℝ) < Fintype.card G := by have := small.size; exact_mod_cast (by omega)

/-- The errors that come from whole states, and not from inner parts, are negligible. -/
theorem SmallLoad.sqrt_div_le (small : SmallLoad X G t) {k : ℝ} (hk : k ≤ t + 4) : √(k / Fintype.card X) ≤ √(tau G t) / 16 := by
  have pos := small.card_pos
  rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt tau_nonneg, tau, div_div]
  exact div_le_div₀ (by positivity) hk (by positivity) (by have := small.rate; exact_mod_cast (by omega))

theorem SmallLoad.two_div_sqrt_le (small : SmallLoad X G t) : 2 / √(Fintype.card X) ≤ √(tau G t) / 16 := by
  have := small.sqrt_div_le (k := 2 ^ 2) (by linarith [Nat.cast_nonneg (α := ℝ) t])
  rwa [Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two] at this

theorem Iteration.card_inner_mem [DecidableEq G] (C : Iteration M Ω X G) (B : Finset G) :
    #(univ.filter fun w => C.inner w ∈ B) * Fintype.card G ≤ #B * Fintype.card X := by
  rw [← card_univ, ← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun c => (C.inner c.1, C.setInner c.1 c.2)) (fun c hc => by simpa using hc) ?_
  exact (Function.LeftInverse.injective (g := fun c => (C.setInner c.2 c.1, C.inner c.2)) fun c => by
    simp [C.setInner_setInner, C.setInner_inner, C.inner_setInner]).injOn

namespace Setting
variable {S : Setting Φ Z M Ω X G} [Fintype Ω] [DecidableEq Ω] [DecidableEq X] {J : Finset (Ω × X)} {z : Z}

/-- All but `|J|` answers can be added to `J`. -/
theorem exists_forbidden (hJ : S.prim.IsDatabase J) (new : ¬S.prim.Defined z J) :
    ∃ forbidden : Finset X, #forbidden ≤ #J ∧ ∀ a ∉ forbidden, S.prim.IsDatabase (insert (S.prim.entry z a) J) := by
  have add {e : Ω × X} (h : ∀ e' ∈ J, e'.1 ≠ e.1 ∧ e'.2 ≠ e.2) : S.prim.IsDatabase (insert e J) :=
    (S.prim.exists_extension hJ h).imp fun _ h => IdealOracle.contains_insert.2 h.symm
  cases point : S.prim.point z with
  | inl x =>
    refine ⟨J.image Prod.snd, card_image_le, fun a ha => add fun e he => ?_⟩
    rw [S.prim.entry_forward point]
    exact ⟨fun h => new ⟨e.2, by rwa [S.prim.entry_forward point, ← show e.1 = x from h]⟩, fun h => ha (mem_image.2 ⟨e, he, h⟩)⟩
  | inr w =>
    refine ⟨J.image fun e => S.prim.back e.1, card_image_le, fun a ha => add fun e he => ?_⟩
    obtain ⟨output, input⟩ := (S.prim.entry_inverse point a _).1 rfl
    exact ⟨fun h => ha (mem_image.2 ⟨e, he, by rw [h, input]⟩),
      fun h => new ⟨S.prim.back e.1, by rwa [← (S.prim.entry_inverse point _ e).2 ⟨h.trans output, rfl⟩]⟩⟩

theorem manyAnswers (S : Setting Φ Z M Ω X G) (t : ℕ) : S.prim.ManyAnswers t (Fintype.card X - t) := fun z J hJ new size => by
  obtain ⟨forbidden, few, allowed⟩ := exists_forbidden hJ new
  have := card_le_card (s := forbiddenᶜ) fun a ha => IdealOracle.mem_answers.2 (allowed a (mem_compl.1 ha))
  rw [card_compl] at this
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega)

/-- If accidents are confined to a fraction (t + 1) / 2^c of the answers, the estimate for rewriting applies with η = 1.02 τ. -/
theorem mostlyKept [DecidableEq M] (small : SmallLoad X G t) (hJ : S.prim.IsDatabase J) (new : ¬S.prim.Defined z J) (size : #J ≤ t)
    {Kept : Finset (Ω × X) → Prop} {f' : S.Table → S.Table} (others : #(extensions f' (S.file J)) ≤ Fintype.card X)
    (accidents : Finset X) (rare : #accidents * Fintype.card G ≤ (t + 1) * Fintype.card X)
    (kept : ∀ a ∉ accidents, S.prim.IsDatabase (insert (S.prim.entry z a) J) → Kept (insert (S.prim.entry z a) J)) :
    MostlyKept (S.prim.forget z) f' Kept S.file (1.02 * tau G t) J := by
  classical
  obtain ⟨forbidden, few, allowed⟩ := exists_forbidden hJ new
  have count : #(forbidden ∪ accidents)ᶜ ≤ #((extensions (S.prim.forget z) J).filter Kept) :=
    card_le_card_of_injOn (fun a => insert (S.prim.entry z a) J) (fun a ha => by
      obtain ⟨free, safe⟩ : a ∉ forbidden ∧ a ∉ accidents := by simpa using ha
      exact mem_filter.2 ⟨IdealOracle.insert_mem_extensions new (IdealOracle.mem_answers.2 (allowed a free)),
        kept a safe (allowed a free)⟩) (IdealOracle.insert_entry_injective new).injOn
  have all : #(extensions (S.prim.forget z) J) ≤ Fintype.card X := (IdealOracle.card_extensions_forget new).trans_le (card_le_univ _)
  unfold MostlyKept
  generalize #((extensions (S.prim.forget z) J).filter Kept) = m at count ⊢
  have cover : (Fintype.card X : ℝ) ≤ m + t + #accidents := by
    have := card_union_le forbidden accidents
    rw [card_compl] at count
    exact_mod_cast (by omega)
  have pos := small.card_pos
  have τ0 : 0 ≤ tau G t := tau_nonneg
  have τC : tau G t * Fintype.card G = t + 4 := div_mul_cancel₀ _ pos.ne'
  have τ1 : 72 * tau G t ≤ 1 := le_of_mul_le_mul_right (by rw [mul_assoc, τC, one_mul]; exact_mod_cast small.size) pos
  have rate : 256 * (Fintype.card G : ℝ) ≤ Fintype.card X := by exact_mod_cast small.rate
  have rare' : #accidents ≤ tau G t * Fintype.card X := le_of_mul_le_mul_right (by
    rw [mul_right_comm, τC]; exact_mod_cast rare.trans (Nat.mul_le_mul_right _ (by omega))) pos
  have most : (1 - 1.004 * tau G t) * Fintype.card X ≤ m := by
    linarith [mul_le_mul_of_nonneg_left rate τ0, Nat.cast_nonneg (α := ℝ) t]
  have enough : (Fintype.card X : ℝ) ≤ (1 + 1.02 * tau G t) * m := by
    have τN : 0 ≤ tau G t * Fintype.card X := by positivity
    linarith [mul_le_mul_of_nonneg_left most τ0, mul_le_mul_of_nonneg_left τ1 τN]
  refine ⟨Nat.pos_of_ne_zero fun zero => ?_, le_trans (by exact_mod_cast all) enough, le_trans (by exact_mod_cast others) enough⟩
  rw [zero, Nat.cast_zero] at enough
  linarith

end Setting

end QuantumSponge
