import Vrf.Math.Ideal.Proof.CoefficientCount
import Common.Tools.Law
/-! # Entries of an ideal cipher: keys that touch no query are equally likely -/
noncomputable section
namespace Vrf.Symmetric.AesMode
open Classical Common Function Finset
open scoped ENNReal
variable {κ X : Type}

/-- A cipher key, an input and an output. -/
abbrev Ent (κ X : Type) := κ × X × X
def Agree (S : Finset (Ent κ X)) (E : κ → Equiv.Perm X) : Prop := ∀ e ∈ S, E e.1 e.2.1 = e.2.2
def Good (S : Finset (Ent κ X)) : Prop := ∀ e ∈ S, ∀ e' ∈ S, e.1 = e'.1 → (e.2.1 = e'.2.1 ↔ e.2.2 = e'.2.2)
/-- The number of entries under one cipher key. -/
def load (S : Finset (Ent κ X)) (a : κ) : ℕ := (S.filter (·.1 = a)).card
theorem Agree.good {S : Finset (Ent κ X)} {E} (h : Agree S E) : Good S := fun e he e' he' k => by
  rw [← h e he, ← h e' he', k, (E _).apply_eq_iff_eq]
variable [Fintype κ] [Fintype X]
theorem agree_eq {S : Finset (Ent κ X)} (h : Good S) : mean (unif (κ → Equiv.Perm X)) (fun E => ind (Agree S E)) =
    ∏ a, ((Fintype.card X).descFactorial (load S a) : ℝ≥0∞)⁻¹ := by
  obtain ⟨T, m, c⟩ : ∃ T : κ → Finset (X × X), (∀ a e, e ∈ T a ↔ (a, e) ∈ S) ∧ ∀ a, (T a).card = load S a := by
    refine ⟨fun a => (S.filter (·.1 = a)).image (·.2), fun a e => ?_, fun a => ?_⟩
    · simp only [mem_image, mem_filter]
      exact ⟨fun ⟨u, ⟨hu, e1⟩, e2⟩ => e1 ▸ e2 ▸ hu, fun hu => ⟨_, ⟨hu, rfl⟩, rfl⟩⟩
    · exact card_image_of_injOn fun e he e' he' x => Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) x
  have := Ideal.cipher_count T
    (fun a e he e' he' x => Prod.ext x ((h (a, e) ((m _ _).1 he) (a, e') ((m _ _).1 he') rfl).1 x))
    (fun a e he e' he' x => Prod.ext ((h (a, e) ((m _ _).1 he) (a, e') ((m _ _).1 he') rfl).2 x) x)
  have i (E : κ → Equiv.Perm X) : Agree S E ↔ ∀ a, ∀ e ∈ T a, E a e.1 = e.2 :=
    ⟨fun H a e he => H _ ((m _ _).1 he), fun H e he => H e.1 e.2 ((m _ _).2 he)⟩
  simp only [i, ← c]
  exact this
/-- A new input takes a given output on a small share of the ciphers. -/
theorem share_value (S : Finset (Ent κ X)) (e : Ent κ X) (new : ∀ u ∈ S, u.1 = e.1 → u.2.1 ≠ e.2.1) {d : ℕ}
    (hd : load S e.1 ≤ d) : mean (unif (κ → Equiv.Perm X)) (fun E => ind (Agree S E ∧ E e.1 e.2.1 = e.2.2)) ≤
      ((Fintype.card X - d : ℕ) : ℝ≥0∞)⁻¹ * mean (unif (κ → Equiv.Perm X)) fun E => ind (Agree S E) := by
  have i (E) : Agree S E ∧ E e.1 e.2.1 = e.2.2 ↔ Agree (insert e S) E := by simp [Agree, and_comm]
  simp only [i]
  by_cases h : ∃ E, Agree (insert e S) E
  swap
  · exact mean_le _ fun E _ => by rw [ind_neg fun a => h ⟨E, a⟩]; exact zero_le
  obtain ⟨E, hE⟩ := h
  have ne : e ∉ S := fun m => new e m rfl rfl
  rw [agree_eq hE.good, agree_eq ((i E).2 hE).1.good, ← mul_prod_erase _ _ (mem_univ e.1), ← mul_prod_erase _ _ (mem_univ e.1),
    ← mul_assoc]
  refine mul_le_mul' ?_ (le_of_eq (prod_congr rfl fun a ha => ?_))
  · have : load (insert e S) e.1 = load S e.1 + 1 := by
      rw [load, filter_insert, if_pos rfl, card_insert_of_notMem fun m => ne (mem_filter.1 m).1]; rfl
    rw [this, Nat.descFactorial_succ, Nat.cast_mul, ENNReal.mul_inv (.inr (by simp)) (.inl (by simp))]
    gcongr
  · rw [load, filter_insert, if_neg (ne_of_mem_erase ha).symm]; rfl

variable [AddCommGroup X]
def shift (k : X) (e : Ent κ X) : Ent κ X := (e.1, e.2.1 + k, e.2.2 + k)
/-- The queried entries with the keyed ones. -/
def known (Q V : Finset (Ent κ X)) (k : X) : Finset (Ent κ X) := Q ∪ V.image (shift k)
/-- No query has the input of a keyed entry. -/
def Clean (Q V : Finset (Ent κ X)) (k : X) : Prop := ∀ e ∈ Q, ∀ e' ∈ V, e.1 = e'.1 → e.2.1 ≠ e'.2.1 + k
omit [Fintype κ] [Fintype X] in
theorem shift_inj (k : X) : Injective (shift (κ := κ) k) := fun a b e => by
  simp only [shift, Prod.mk.injEq, add_left_inj] at e; exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
omit [Fintype κ] [Fintype X] in
theorem load_shift (V : Finset (Ent κ X)) (k : X) (a) : load (V.image (shift k)) a = load V a := by
  rw [load, filter_image, card_image_of_injective _ (shift_inj k)]; rfl
omit [Fintype κ] [Fintype X] in
theorem load_known_le (Q V : Finset (Ent κ X)) (k : X) (a) : load (known Q V k) a ≤ load Q a + load V a := by
  rw [← load_shift V k, load, known, filter_union]; exact card_union_le _ _
omit [Fintype κ] [Fintype X] in
theorem load_known {Q V : Finset (Ent κ X)} {k} (c : Clean Q V k) (a) : load (known Q V k) a = load Q a + load V a := by
  rw [← load_shift V k, load, known, filter_union, card_union_of_disjoint]
  · rfl
  refine disjoint_filter_filter (disjoint_left.2 fun e he m => ?_)
  obtain ⟨e', h', rfl⟩ := mem_image.1 m
  exact c _ he _ h' rfl rfl
/-- Among the keys and ciphers that fit, a clean key lies in T on a small share. -/
theorem share_keys (Q V : Finset (Ent κ X)) (T : Finset X) {d : ℕ} (hd : 2 * ∑ e ∈ Q, load V e.1 ≤ d)
    (hN : d < Fintype.card X) :
    mean (unif X) (fun k => mean (unif (κ → Equiv.Perm X)) fun E => ind (Agree (known Q V k) E ∧ Clean Q V k ∧ k ∈ T)) ≤
      T.card * ((Fintype.card X - d : ℕ) : ℝ≥0∞)⁻¹ *
        mean (unif X) fun k => mean (unif (κ → Equiv.Perm X)) fun E => ind (Agree (known Q V k) E) := by
  by_cases h : ∃ k E, Agree (known Q V k) E ∧ Clean Q V k ∧ k ∈ T
  swap
  · exact mean_le _ fun k _ => mean_le _ fun E _ => by rw [ind_neg fun a => h ⟨k, E, a⟩]; exact zero_le
  obtain ⟨k₀, E₀, h₀, -, t₀⟩ := h
  set c := ∏ a, ((Fintype.card X).descFactorial (load Q a + load V a) : ℝ≥0∞)⁻¹
  have eq {k} (g : Good (known Q V k)) (cl : Clean Q V k) :
      mean (unif (κ → Equiv.Perm X)) (fun E => ind (Agree (known Q V k) E)) = c := by
    simp only [agree_eq g, load_known cl, c]
  let bad := Q.biUnion fun e => (V.filter (·.1 = e.1)).image (e.2.1 - ·.2.1) ∪ (V.filter (·.1 = e.1)).image (e.2.2 - ·.2.2)
  have hb : bad.card ≤ d := by
    refine card_biUnion_le.trans (le_trans ?_ hd)
    rw [mul_sum]
    exact sum_le_sum fun e _ => (card_union_le _ _).trans (by
      rw [two_mul]; exact add_le_add card_image_le card_image_le)
  have low (k) : ind (k ∈ badᶜ) * c ≤ mean (unif (κ → Equiv.Perm X)) fun E => ind (Agree (known Q V k) E) := by
    by_cases m : k ∈ badᶜ
    swap
    · rw [ind_neg m, zero_mul]; exact zero_le
    have cl : ∀ e ∈ Q, ∀ e' ∈ V, e.1 = e'.1 → e.2.1 ≠ e'.2.1 + k ∧ e.2.2 ≠ e'.2.2 + k := fun e he e' he' x =>
      ⟨fun y => mem_compl.1 m (mem_biUnion.2 ⟨e, he, mem_union_left _ (mem_image.2 ⟨e', mem_filter.2 ⟨he', x.symm⟩, by simp [y]⟩)⟩),
        fun y => mem_compl.1 m (mem_biUnion.2 ⟨e, he, mem_union_right _ (mem_image.2 ⟨e', mem_filter.2 ⟨he', x.symm⟩, by simp [y]⟩)⟩)⟩
    rw [ind_pos m, one_mul, eq ?_ fun e he e' he' x => (cl e he e' he' x).1]
    intro e he e' he' x
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 he' with he' | he'
    · exact h₀.good _ (mem_union_left _ he) _ (mem_union_left _ he') x
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 he'
      exact iff_of_false (cl _ he _ hu x).1 (cl _ he _ hu x).2
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      exact iff_of_false (cl _ he' _ hu x.symm).1.symm (cl _ he' _ hu x.symm).2.symm
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      obtain ⟨u', hu', rfl⟩ := mem_image.1 he'
      simpa [shift] using h₀.good _ (mem_union_right _ (mem_image_of_mem _ hu)) _ (mem_union_right _ (mem_image_of_mem _ hu')) x
  have cnt (U : Finset X) : mean (unif X) (fun k => ind (k ∈ U)) = U.card * (Fintype.card X : ℝ≥0∞)⁻¹ := by
    rw [mean_unif, div_eq_mul_inv]; rw [← sum_subset (subset_univ U) fun a _ h => ind_neg h, sum_congr rfl fun a h => ind_pos h]; simp
  calc _ ≤ mean (unif X) fun k => ind (k ∈ T) * c := mean_mono _ fun k _ => by
        by_cases h : ∃ E, Agree (known Q V k) E ∧ Clean Q V k ∧ k ∈ T
        · obtain ⟨E, a, cl, t⟩ := h
          rw [ind_pos t, one_mul, ← eq a.good cl]; exact mean_mono _ fun E _ => ind_mono And.left
        · exact mean_le _ fun E _ => by rw [ind_neg fun a => h ⟨E, a⟩]; exact zero_le
    _ = T.card * ((Fintype.card X : ℝ≥0∞)⁻¹ * c) := by rw [mean_mul_const, cnt, mul_assoc]
    _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right (mean_mono _ fun k _ => low k) _)) _
        rw [mean_mul_const, cnt, mul_assoc, ← mul_assoc]
        refine le_mul_of_one_le_left zero_le ?_
        rw [← ENNReal.inv_mul_cancel (a := ((Fintype.card X - d : ℕ) : ℝ≥0∞)) (by rw [Nat.cast_ne_zero]; omega) (by simp)]
        gcongr; rw [card_compl]; omega
end Vrf.Symmetric.AesMode
