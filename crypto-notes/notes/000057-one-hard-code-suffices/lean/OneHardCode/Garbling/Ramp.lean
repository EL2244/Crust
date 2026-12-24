import OneHardCode.Garbling.Degree
import OneHardCode.Ring.Exponents
import Shared.Algebra.Counting.RandomMatrix

/-!
# A secret sharing that no monomial can read

Cut a string into `t + r` blocks, and let a linear map of it be the secret. A monomial of degree `t` avoids some `r` blocks. For a
random map, any `r` blocks can make the secret anything, so the bits outside them say nothing about it. This is the ramp secret
sharing in the proof of Lemma 15.15.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {Keys : Type} [AddCommGroup Keys] {t j : ℕ}

/-- A secret sharing of the keys among the bits `K`, with at most `2 ^ j` parts. Every monomial of degree `t` avoids a part, and
the bits outside a part are independent of the keys. -/
structure Ramp (K Keys : Type) [AddCommGroup Keys] (t j : ℕ) : Type 1 where
  Part : Type
  [fintype : Fintype Part]
  card_le : card Part ≤ 2 ^ j
  deal : Keys → Law (K → F2)
  recover : (K → F2) → Keys
  avoided : Monomial K t → Part
  affine : Affine recover
  correct : ∀ κ, ∀ x ∈ (deal κ).support, recover x = κ
  /-- The keys can be put in last, without touching the monomials that avoid a given part. -/
  hides : ∀ part, ∃ (base : Law (K → F2)) (lift : Keys → K → F2),
    (∀ κ, deal κ = base.map (· + lift κ)) ∧ ∀ κ B, avoided B = part → ∀ i ∈ B.1, lift κ i = 0

attribute [instance] Ramp.fintype

/-- Take `t + r` blocks of `h` bits and a random linear map. A part is any set of `r` blocks. -/
theorem exists_ramp [Module F2 Keys] [Finite Keys] {r h : ℕ} (blocks : t + r ≤ 2 ^ j) (enough : dim Keys + r * j < r * h) :
    Nonempty (Ramp (Fin (t + r) × Fin h) Keys t (r * j)) := by
  classical
  have parts : card {U : Finset (Fin (t + r)) // U.card = r} ≤ 2 ^ (r * j) := by
    rw [card_finset_len, card_fin]
    exact (Nat.choose_le_pow _ _).trans (Exponent.pow blocks)
  let inside (U : {U : Finset (Fin (t + r)) // U.card = r}) (i : U.1 × Fin h) : Fin (t + r) × Fin h := (i.1, i.2)
  -- By a union bound, there are columns `G` such that those of each part span all keys.
  have rare (U) : ((unif (Fin (t + r) × Fin h → Keys)).pr fun G => Submodule.span F2 (Set.range fun i => G (inside U i)) ≠ ⊤) ≤
      2 ^ dim Keys / 2 ^ (r * h) := by
    have uniform : (law fun (G : Fin (t + r) × Fin h → Keys) i => G (inside U i)) = unif _ :=
      law_onto (Subtype.val_injective.prodMap Function.injective_id).surjective_comp_right
    exact (pr_unif_comp uniform fun G => Submodule.span F2 (Set.range G) ≠ ⊤).trans_le
      (pr_span_ne_top_le.trans (by simp [dim, U.2]))
  obtain ⟨G, spans⟩ := Law.exists_forall_not _ ((Finset.sum_le_sum fun U _ => rare U).trans_lt <| by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast (Exponent.mul parts le_rfl).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))
  choose solve solves using fun U (κ : Keys) =>
    (Submodule.mem_span_range_iff_exists_fun F2).1 (not_not.1 (spans U) ▸ Submodule.mem_top (x := κ))
  let lift (U κ) := codeword (fun i => unit (inside U i)) (solve U κ)
  have lifts (U κ) : codeword G (lift U κ) = κ := by simpa only [lift, codeword_codeword, codeword_unit] using! solves U κ
  choose avoided disjoint size using fun B : Monomial (Fin (t + r) × Fin h) t =>
    Finset.exists_subset_card_eq (s := (B.1.image Prod.fst)ᶜ) (n := r)
      (by have := (Finset.card_image_le (f := Prod.fst)).trans B.2; rw [Finset.card_compl, card_fin]; omega)
  -- The dealer draws a uniform preimage of the keys. It does not matter in which part the particular solution lies.
  let kernel := (AddMonoidHom.mk' _ (codeword_add G)).ker
  refine ⟨_, parts, fun κ => law fun z : kernel => z.1 + lift ⟨_, size .one⟩ κ, codeword G, fun B => ⟨_, size B⟩, by affine,
    fun κ x drawn => ?_, fun U => ⟨law fun z : kernel => z.1, lift U, fun κ => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := mem_support_law.1 drawn
    rw [codeword_add, lifts, show codeword G z.1 = 0 from z.2, zero_add]
  · rw [law_map]
    refine (law_shift (⟨lift U κ + lift ⟨_, size .one⟩ κ, ?_⟩ : kernel) _).symm.trans (law_congr fun z => ?_)
    · exact (codeword_add G _ _).trans (by rw [lifts, lifts, F2.module_add_self])
    · exact (add_assoc _ _ _).trans (congrArg _ (add_add_cancel_right _ _))
  · rintro κ B rfl i hi
    refine (codeword_at _ _ _).trans (Finset.sum_eq_zero fun q _ => ?_)
    have : i ≠ inside _ q := fun e => Finset.mem_compl.1 (disjoint B q.1.2) (Finset.mem_image.2 ⟨i, hi, e ▸ rfl⟩)
    simp [unit_apply, this]

end OneHardCode.Planting
