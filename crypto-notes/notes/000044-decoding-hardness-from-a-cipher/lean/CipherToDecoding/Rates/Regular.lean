import CipherToDecoding.Rates.Shapes
import Shared.Probability.Birthday

/-!
# Regular secrets

A secret is *regular* if it consists of blocks that each hold exactly one 1. Any sparse secret can be made regular: hash
its coordinates into so many blocks that its support has no collision, and give each block a parity bit.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Filter Function Matrix
open Fintype (card)

/-- Each block `l` of `e` has exactly one 1. -/
def Regular {L B : Type} (e : L × B → F2) : Prop := ∀ l, ∃ b, e (l, b) = 1 ∧ ∀ b' ≠ b, e (l, b') = 0

section
variable {C L : Type} [Fintype C] [DecidableEq L]

/-- Coordinate `j` goes to the block `hash j`, and the place `none` of a block holds its parity. -/
def hashInto (hash : C → L) : (C → F2) →+ L × Option C → F2 :=
  .mk' (fun e c =>
      c.2.elim (∑ j, if hash j = c.1 then e j else 0) fun j => if hash j = c.1 then e j else 0) fun e e' => by
    funext ⟨l, o⟩
    cases o <;> simp [← Finset.sum_add_distrib, ite_add_ite]

theorem hashInto_injective (hash : C → L) : Injective (hashInto hash) := fun e e' same =>
  funext fun j => by simpa [hashInto] using congrFun same (hash j, some j)

/-- If the support has no collision, then complementing the parity bits gives a regular vector. -/
theorem regular_hashInto {hash : C → L} {e : C → F2} (apart : Injective fun j : {j // e j ≠ 0} => hash j) :
    Regular (hashInto hash e + fun c => c.2.elim 1 fun _ => 0) := by
  intro l
  by_cases used : ∃ j, hash j = l ∧ e j ≠ 0
  · obtain ⟨j, rfl, hj⟩ := used
    have others (i) (ne : i ≠ j) : (if hash i = hash j then e i else 0) = 0 := ite_eq_right_iff.2 fun same =>
      by_contra fun hi => ne (congrArg Subtype.val (@apart ⟨i, hi⟩ ⟨j, hj⟩ same))
    refine ⟨some j, by simpa [hashInto] using F2.eq_one_of_ne_zero hj, ?_⟩
    rintro (_ | i) ne
    · change (∑ i, if hash i = hash j then e i else 0) + 1 = 0
      rw [Fintype.sum_eq_single j others, ite_eq_left rfl, F2.eq_one_of_ne_zero hj]
      rfl
    · exact (add_zero _).trans (others i fun same => ne (congrArg some same))
  · have empty (i) : (if hash i = l then e i else 0) = 0 :=
      ite_eq_right_iff.2 fun same => by_contra fun hi => used ⟨i, same, hi⟩
    refine ⟨none, by simp [hashInto, empty], ?_⟩
    rintro (_ | i) ne
    exacts [(ne rfl).elim, (add_zero _).trans (empty i)]

end

/-- The regular secrets with `λ ^ 3` blocks, each a little longer than a secret of `S`. -/
abbrev Shape.regular (S : Shape) : Shape where
  Col s := Fin (2 ^ (3 * s)) × Option (S.Col s)
  ok _ := Regular

theorem Shape.weight_regular (S : Shape) : S.regular.Weight 3 := .of_forall fun s e regular => by
  classical
  choose b _ rest using regular
  refine (hammingNorm_le_card (s := Finset.univ.image fun l => (l, b l)) fun c hc => ?_).trans
    (Finset.card_image_le.trans (by simp))
  exact rest c.1 c.2 fun same => hc (Finset.mem_image.2 ⟨c.1, Finset.mem_univ _, Prod.ext rfl same.symm⟩)

/-- A secret of weight `λ` stays hard when it is made regular. We condition on having no collision. -/
theorem Shape.Exact.regular {S : Shape} {r : ℕ} (exact : S.Exact r) (weight : S.Weight 1) : S.regular.Exact r := by
  intro R _ _ rows
  obtain ⟨μ, ok, hard⟩ := exact R rows
  let hashed (s) (hash : S.Col s → Fin (2 ^ (3 * s))) :=
    (μ s).map fun e => hashInto hash e + fun c => c.2.elim 1 fun _ => 0
  refine exists_hard_of_likely (fun s => (unif _).bind (hashed s))
    (hard_bind (f := fun s hash => syndrome (R s) (hashed s hash)) (fun _ => unif _) fun hash _ =>
      hard_syndrome_map hard (fun s => hashInto (hash s)) _ (.of_forall fun _ => hashInto_injective _)) (.const 2) ?_
  filter_upwards [ok, weight, ((UpTo.self 1).mul (.self 1)).mul (.of_small (.const 2))] with s ok weight room
  rw [Nat.cast_ofNat, ← div_le_iff₀' two_pos]
  refine le_of_le_of_eq (Law.const_le_ex_support (μ s) fun e he => ?_)
    (Law.pr_prod' (unif (S.Col s → Fin (2 ^ (3 * s)))) (μ s)
      fun p => Regular (hashInto p.1 p.2 + fun c => c.2.elim 1 fun _ => 0)).symm
  have light : card {j // e j ≠ 0} ≤ 2 ^ (1 * s) := (Fintype.card_subtype _).trans_le (weight e (ok e he))
  have collision := (pr_unif_comp (law_restrict (Ω := Fin (2 ^ (3 * s))) (Subtype.val_injective (p := (e · ≠ 0))))
    (¬Injective ·)).trans_le (pr_not_injective.trans (c := 1 / 2) (by
      rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) two_pos, one_mul, sq]
      exact_mod_cast le_trans (by gcongr) room))
  rw [Law.pr_not] at collision
  exact le_trans (by linarith) (Law.pr_mono _ fun _ => regular_hashInto)

end CipherToDecoding.Rates
