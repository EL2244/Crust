import Shared.Probability.Basic
import Shared.Probability.Part
import Shared.Complexity.Math.F2
import Shared.Cryptography.Definitions.Attackers

/-! # Balanced intervals (Lemma 9.6)

A forgotten argument has to be an exactly uniform bit, but a uniform key does not have exactly as many zeros as ones. So
we slide an interval along the key. The number of ones changes by at most one in each step. If it never hits the middle,
then it stays on one side, even on `J` disjoint intervals, and that has probability `2 / 2 ^ J`. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography Finset

variable {Y : Type} [Fintype Y] [Nonempty Y] {l : ℕ}

/-- The bit of `x` at a uniform position of `I` is uniform. -/
def Balanced (I : Finset Y) (x : Y → F2) : Prop := ((unif Y).cond (· ∈ I)).map x = unif F2

theorem hammingNorm_eq_sum_val (y : Str l) : hammingNorm y = ∑ j, (y j).val :=
  have bit : ∀ b : F2, (if b ≠ 0 then 1 else 0) = b.val := by decide
  (card_filter _ _).trans (sum_congr rfl fun j _ => bit (y j))

theorem hammingNorm_add_complement (y : Str l) : hammingNorm y + hammingNorm (y + 1) = l := by
  have one : ∀ b : F2, b.val + (b + 1).val = 1 := by decide
  simp only [hammingNorm_eq_sum_val, ← sum_add_distrib, Pi.add_apply, Pi.one_apply, one]
  simp

theorem pr_few_ones : ((unif (Str (2 * l))).pr fun y => hammingNorm y < l) ≤ 1 / 2 := by
  have symmetric := pr_unif_comp (law_add_right (1 : Str (2 * l))) fun y => hammingNorm y < l
  have exclusive := (unif (Str (2 * l))).pr_or_of_disjoint (E := fun y => hammingNorm y < l)
    (F := fun y => hammingNorm (y + 1) < l) fun y => by have := hammingNorm_add_complement y; omega
  linarith [(unif (Str (2 * l))).pr_le_one fun y => hammingNorm y < l ∨ hammingNorm (y + 1) < l]

theorem balanced_of_ones [DecidableEq Y] {f : Fin (2 * l) → Y} (hl : 0 < l) (inj : Function.Injective f) {x : Y → F2}
    (h : hammingNorm (x ∘ f) = l) : Balanced (univ.image f) x := by
  have : Nonempty (Fin (2 * l)) := ⟨⟨0, by omega⟩⟩
  have some : (univ.filter (· ∈ univ.image f)).Nonempty := ⟨f ⟨0, by omega⟩, by simp⟩
  have half : ((law f).pr fun y => x y = 1) = 1 / 2 := by
    have count : ∑ j, (if x (f j) = 1 then 1 else 0 : ℝ) = l := by
      simp only [← F2.cast_val]
      exact_mod_cast (hammingNorm_eq_sum_val _).symm.trans h
    have pos : (0 : ℝ) < l := Nat.cast_pos.2 hl
    rw [pr_law, Law.pr_eq, ex_unif, count, Fintype.card_fin]
    push_cast
    field_simp
  rw [Balanced, unif_cond _ some, ← law_eq_unifOn_of_injective inj some (by simp), Law.map_eq_bernoulliBit, half,
    bernoulliBit_half]

/-- A sliding count that never equals `l` stays on one side of `l`. -/
theorem stays_on_one_side (y : ℕ → F2) (s : ℕ) (never : ∀ t ≤ s, (hammingNorm fun j : Fin (2 * l) => y (t + j)) ≠ l) :
    (hammingNorm fun j : Fin (2 * l) => y (s + j)) < l ↔ (hammingNorm fun j : Fin (2 * l) => y (0 + j)) < l := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have slide : (y s).val + (hammingNorm fun j : Fin (2 * l) => y (s + 1 + j)) =
        (hammingNorm fun j : Fin (2 * l) => y (s + j)) + (y (s + 2 * l)).val := by
      have := (Fin.sum_univ_succ fun j : Fin (2 * l + 1) => (y (s + j)).val).symm.trans (Fin.sum_univ_castSucc _)
      simpa only [hammingNorm_eq_sum_val, Fin.val_zero, add_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
        add_assoc, add_comm 1] using this
    have leaves := (y s).val_lt
    have enters := (y (s + 2 * l)).val_lt
    have before := never s (by omega)
    have after := never (s + 1) le_rfl
    rw [← ih fun t ht => never t (by omega)]
    omega

/-- Disjoint intervals have independent counts. -/
theorem pr_all_few_ones {J : ℕ} {f : Fin J × Fin (2 * l) → Y} (inj : Function.Injective f) :
    ((unif (Y → F2)).pr fun x => ∀ q, (hammingNorm fun j => x (f (q, j))) < l) ≤ 1 / 2 ^ J := by
  rw [pr_unif_comp (law_restrict (Ω := F2) inj) fun y => ∀ q, (hammingNorm fun j => y (q, j)) < l]
  calc _ = (unif (Fin J → Str (2 * l))).pr fun y => ∀ q, hammingNorm (y q) < l :=
        pr_unif_equiv (Equiv.curry (Fin J) (Fin (2 * l)) F2) fun y => ∀ q, hammingNorm (y q) < l
    _ ≤ 1 / 2 ^ J := by
        rw [pr_unif_forall fun y : Str (2 * l) => hammingNorm y < l, Fintype.card_fin, ← one_div_pow]
        exact pow_le_pow_left₀ (Law.pr_nonneg _ _) pr_few_ones J

/-- **Lemma 9.6.** There are few sets, each with a share `1 / J` of the positions, such that almost every key is balanced
on one of them. -/
theorem exists_intervals {J : ℕ} (size : Fintype.card Y = J * (2 * l)) :
    ∃ n ≤ Fintype.card Y, ∃ I : Fin n → Finset Y, (∀ s, (unif Y).pr (· ∈ I s) = 1 / J) ∧
      ((unif (Y → F2)).pr fun x => ∀ s, ¬Balanced (I s) x) ≤ 2 / 2 ^ J := by
  classical
  have pos : 0 < J * (2 * l) := size ▸ Fintype.card_pos
  have hJ : 0 < J := Nat.pos_of_mul_pos_right pos
  have hl : 0 < l := by have := Nat.pos_of_mul_pos_left pos; omega
  have fits : 2 * l ≤ J * (2 * l) := Nat.le_mul_of_pos_left _ hJ
  obtain ⟨position, distinct⟩ : ∃ p : ℕ → Y, ∀ a < J * (2 * l), ∀ b < J * (2 * l), p a = p b → a = b :=
    ⟨fun a => (Fintype.equivFinOfCardEq size).symm ⟨a % _, Nat.mod_lt _ pos⟩, fun a ha b hb h => by
      simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h⟩
  let interval (s : ℕ) (j : Fin (2 * l)) : Y := position (s + j)
  have inj (s : Fin (J * (2 * l) - 2 * l + 1)) : Function.Injective (interval s) := fun a b h => by
    have := distinct (s + a) (by omega) (s + b) (by omega) h
    omega
  refine ⟨J * (2 * l) - 2 * l + 1, by omega, fun s => univ.image (interval s), fun s => ?_, ?_⟩
  · have : (0 : ℝ) < l := Nat.cast_pos.2 hl
    rw [pr_unif_mem, card_image_of_injective _ (inj s), size, card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have inside (q : Fin J) : q * (2 * l) + 2 * l ≤ J * (2 * l) := (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ q.2)
  have few := pr_all_few_ones (f := fun p : Fin J × Fin (2 * l) => interval (p.1 * (2 * l)) p.2) fun p p' h => by
    have := inside p.1
    have := inside p'.1
    have := distinct (p.1 * (2 * l) + p.2) (by omega) (p'.1 * (2 * l) + p'.2) (by omega) h
    exact finProdFinEquiv.injective (Fin.ext (show p.2 + 2 * l * p.1 = p'.2.val + 2 * l * p'.1 by linarith))
  have many := (pr_unif_comp (law_add_right (1 : Y → F2)) _).trans_le few
  refine (Law.pr_le_add _ fun x unbalanced => ?_).trans ((add_le_add few many).trans_eq (by ring))
  have never (q : Fin J) (s : ℕ) (hs : s ≤ q * (2 * l)) : (hammingNorm fun j => x (interval s j)) ≠ l := fun h =>
    have := inside q
    unbalanced ⟨s, by omega⟩ (balanced_of_ones hl (inj _) h)
  have side (q : Fin J) := stays_on_one_side (fun a => x (position a)) _ (never q)
  by_cases start : (hammingNorm fun j => x (interval 0 j)) < l
  · exact .inl fun q => (side q).2 start
  · refine .inr fun q => ?_
    have total := hammingNorm_add_complement fun j => x (interval (q * (2 * l)) j)
    have above : ¬(hammingNorm fun j => x (interval (q * (2 * l)) j)) < l := mt (side q).1 start
    have := never q _ le_rfl
    exact show hammingNorm ((fun j => x (interval (q * (2 * l)) j)) + 1) < l by omega

end NoisyXor.Parities
