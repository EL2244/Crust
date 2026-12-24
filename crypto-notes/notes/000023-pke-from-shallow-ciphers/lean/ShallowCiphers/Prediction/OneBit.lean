import ShallowCiphers.Background.Basic
import ShallowCiphers.Background.Depth

/-! # A cipher as a function with one output bit

The input is a plaintext followed by the name of a position, and the output is the bit of the ciphertext at that
position. This function is about as shallow as the cipher, and a learner for it predicts the cipher. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Function

variable {l n b d : ℕ} {E : Str l → Str n → Str n} {name : Fin n → Str b}

/-- The bit of the ciphertext with the given name, or 0 if no position has that name. The key is padded to v bits. -/
def namedBit (E : Str l → Str n → Str n) (name : Fin n → Str b) (v : ℕ) (p : Str v × Str (n + b)) : F2 :=
  extend name (E (resize v l p.1) (left p.2)) 0 (right p.2)

private theorem extend_eq_sum (distinct : Injective name) (y : Str n) (j : Str b) :
    extend name y 0 j = ∑ i, (if name i = j then 1 else 0) * y i := by
  by_cases named : ∃ i, name i = j
  · obtain ⟨i, rfl⟩ := named
    rw [distinct.extend_apply, Finset.sum_eq_single i (fun i' _ ne => by simp [distinct.ne ne]) (by simp)]
    simp
  · rw [extend_apply' _ _ _ named, Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun e => named ⟨i, e⟩, zero_mul]]
    rfl

theorem hasDepth_namedBit (distinct : Injective name) (few : n ≤ 2 ^ b) (v : ℕ)
    (shallow : ∀ j, HasDepth (fun p : Str l × Str n => E p.1 p.2 j) d) :
    HasDepth (namedBit E name v) (d + 2 * b + 1 + b) := by
  refine (HasDepth.sum (by simpa using few) fun i => HasDepth.gate (· * ·) ?_ ?_).congr
    fun p => extend_eq_sum distinct _ _
  · exact ((hasDepth_any fun j : Str b => if name i = j then 1 else 0).comp_proj
      (f := fun p : Str v × Str (n + b) => right p.2) (by fun_prop)).mono (by simp)
  · exact ((shallow i).comp_proj (f := fun p : Str v × Str (n + b) => (resize v l p.1, left p.2))
      (by fun_prop)).mono (by omega)

/-- Run the learner once for each position. -/
theorem predicted_of_learned {v Z : ℕ} {δ : ℝ} (distinct : Injective name) (short : l ≤ v)
    (accurate : 2 ^ b * δ ≤ 1 / 100) (h : LearnedInSize (namedBit E name v) Z δ) : PredictedInSize E (n * Z) := by
  obtain ⟨A, size, learns⟩ := h
  let table (codebook : Str n → Str n) : Table (n + b) := fun z => extend name (codebook (left z)) 0 (right z)
  have free : IsProj table := .pi fun z => (IsProj.apply _).comp (.extend name (.apply _) (.const _))
  refine ⟨fun p i => A (table p.1, Fin.append p.2 (name i)), ?_, fun k => ?_⟩
  · simpa using HasCirc.pi_const fun i : Fin n => size.comp_proj
      (f := fun p : (Str n → Str n) × Str n => (table p.1, Fin.append p.2 (name i)))
      ((free.comp IsProj.id.fst).prodMk (.append IsProj.id.snd (.const _)))
  · let wrong (z : Str (n + b)) : Prop := A (table (E k), z) ≠ table (E k) z
    have rare : (unif (Str n × Str b)).pr (fun p => wrong (Fin.append p.1 p.2)) ≤ δ := by
      refine (pr_unif_equiv (Fin.appendEquiv n b) wrong).trans_le ?_
      simpa only [namedBit, resize_resize short] using learns (resize l v k)
    -- The ciphertext is right unless the learner errs at one of the 2^b names.
    have some_wrong := (unif (Str n)).pr_mono (E := fun x => ¬(fun i => A (table (E k), Fin.append x (name i))) = E k x)
      (E' := fun x => ∃ j, wrong (Fin.append x j)) fun x differ => by
        obtain ⟨i, ne⟩ := ne_iff.1 differ
        exact ⟨name i, by simpa [wrong, table, distinct.extend_apply] using ne⟩
    have union := some_wrong.trans (Law.pr_exists_le _ fun j x => wrong (Fin.append x j))
    rw [← unif_prod_unif, Law.pr_prod'] at rare
    rw [Law.pr_not, sum_eq_card_mul_ex_unif, show (Fintype.card (Str b) : ℝ) = 2 ^ b by simp] at union
    linarith [mul_le_mul_of_nonneg_left rare (show (0 : ℝ) ≤ 2 ^ b by positivity)]

theorem PredictedInSize.mono {Z Z' : ℕ} (h : PredictedInSize E Z) (le : Z ≤ Z') : PredictedInSize E Z' :=
  let ⟨A, size, predicts⟩ := h
  ⟨A, size.mono le, predicts⟩

end ShallowCiphers
