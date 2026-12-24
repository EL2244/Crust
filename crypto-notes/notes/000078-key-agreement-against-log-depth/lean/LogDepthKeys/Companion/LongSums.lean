import LogDepthKeys.Basic
import LogDepthKeys.Affine.Discount.Rates
import RandomizedEncodings.Garbling.Perfect
import RandomizedEncodings.Junk.Lines
import RandomizedEncodings.Stacking.LongSums

/-!
# Labels of long sums, from the companion note 000121

Proposition 8.3 (a) of the companion note, for a locally correctable code: many labels of any sum of symbols cost few
labels of symbols each, however long the sum is.
-/

noncomputable section

namespace LogDepthKeys.Discount

open Complexity Finset
open RandomizedEncodings (LabelEncoding labels)

/-- A linear encoding with public state is a private replacement. It hides because of Lemma 7.4: every string that
decodes to the old labels occurs for some coins. -/
theorem replaceable_of_linear {Y : Type} {m m' : ℕ} {ψ : Fin m → Y → F2} {φ : Fin m' → Y → F2} (E : LabelEncoding ψ φ)
    (linear : IsLinearMap F2 E.encoder) : Replaceable ψ φ := by
  have additive {n} (ψ : Fin n → Y → F2) (p p' i y) : labels ψ (p + p') y i = labels ψ p y i + labels ψ p' y i := by
    simp only [labels, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  have pairs {a : Fin m → Y → F2} (ha : ∀ i, a i ∈ label (ψ i)) : ∃ p, ∀ i y, a i y = labels ψ p y i := by
    choose α β h using fun i => mem_label.1 (ha i)
    exact ⟨fun i => (α i, β i), h⟩
  refine ⟨{
    rel a b := ∃ x : _ × _, (∀ i y, a i y = labels ψ x.1 y i) ∧ ∀ j y, b j y = labels φ (E.encoder x) y j
    mem_old := fun ⟨_, ha, _⟩ i => mem_label.2 ⟨_, _, ha i⟩
    mem_new := fun ⟨_, _, hb⟩ j => mem_label.2 ⟨_, _, hb j⟩
    total _ ha := let ⟨p, hp⟩ := pairs ha; ⟨_, (p, 0), hp, fun _ _ => rfl⟩
    add := fun ⟨x, ha, hb⟩ ⟨x', ha', hb'⟩ =>
      ⟨x + x', by simp [additive, ha, ha'], by simp [linear.map_add, additive, hb, hb']⟩
    correct := ?correct
    hides := ?hides }⟩
  case correct =>
    rintro a b ⟨x, ha, hb⟩ y zero i
    have same : labels φ (E.encoder x) y = labels φ (E.encoder 0) y :=
      funext fun j => by rw [← hb, zero, linear.map_zero]; simp [labels]
    rw [ha, (E.correct y x.1 x.2).symm.trans ((congrArg _ same).trans (E.correct y 0 0))]
    simp [labels]
  case hides =>
    rintro a b ⟨x, ha, hb⟩ y a' ha' same
    obtain ⟨p, hp⟩ := pairs ha'
    obtain ⟨r, hr⟩ := E.exists_coins (pairs := p)
      ((E.correct y x.1 x.2).trans (funext fun i => by rw [← ha, ← hp, same]))
    exact ⟨_, ⟨(p, r), hp, fun _ _ => rfl⟩, fun j => ((hb j y).trans (congrFun hr j)).symm⟩

/-- Each symbol is the sum of every one of at least `|Ω| / r` disjoint groups of symbols. -/
def LocallyCorrectable {Y Ω : Type} [Fintype Ω] (q : Ω → Y → F2) (r : ℕ) : Prop :=
  ∀ ω, ∃ (σ G : Type) (_ : Fintype σ) (_ : Fintype G) (group : σ × G → Ω), Function.Injective group ∧
    Fintype.card Ω ≤ r * Fintype.card σ ∧ ∀ i y, ∑ z, q (group (i, z)) y = q ω y

/-- **Proposition 8.3 (a) of the companion note.** If the code has length `2 ^ r`, the rate is `O(r⁶)` and the batch has
`2 ^ O(r⁷)` labels. -/
theorem hasRate_sum_of_locallyCorrectable : ∃ C : ℕ, ∀ r ≥ 1, ∀ (Y Ω : Type) [Fintype Ω] [Nonempty Ω] (q : Ω → Y → F2),
    Fintype.card Ω ≤ 2 ^ r → LocallyCorrectable q r →
    ∀ s : Finset Ω, HasRate (fun y => ∑ ω ∈ s, q ω y) (C * r ^ 6) (2 ^ (C * r ^ 7)) q := by
  obtain ⟨C, long_sums⟩ := RandomizedEncodings.long_sums
  refine ⟨8 * C, fun r hr Y Ω _ _ q length correctable s => ?_⟩
  -- In the companion's words, the symbols form a family that represents each of them.
  let e := Fintype.equivFin Ω
  have family : RandomizedEncodings.IsFamily q r r fun i => q (e.symm i) :=
    ⟨‹_›, length, fun i =>
      let ⟨_, _, _, _, _, disjoint, many, sums⟩ := correctable (e.symm i)
      .of_groups disjoint many sums⟩
  obtain ⟨B, hB, batch, n, rate, ω, encodings⟩ := (long_sums Y Ω _ _ _ q _ hr hr Fintype.card_pos family).1
  obtain ⟨E, -, linear, -⟩ := encodings (∑ ω ∈ s, q ω) (sum_mem fun ω _ => Submodule.subset_span ⟨e ω, by simp⟩)
  have small : C * r ^ 4 * Nat.log 2 (2 * Fintype.card Ω) ^ 2 ≤ C * r ^ 4 * (2 * r) ^ 2 := by
    gcongr
    exact (Nat.log_mono_right (Size.mul (a := 1) le_rfl length (by omega))).trans (Nat.log_pow one_lt_two _).le
  rw [← sum_fn]
  exact (HasRate.of_batch hB (.of_list ω (replaceable_of_linear E linear) ((Fintype.card_fin n).trans_le rate))).mono
    (by linarith) (Size.mono batch (by linarith [Nat.mul_le_mul_left r small, Nat.zero_le (C * r ^ 7)]))

end LogDepthKeys.Discount
