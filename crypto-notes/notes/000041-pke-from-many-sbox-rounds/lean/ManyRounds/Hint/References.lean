import ManyRounds.Cipher.RandomSBox
import ManyRounds.Hint.Negligible
import ManyRounds.Trials

/-! # Random lists of references give fingerprints

A list of h/4 random references, where h is the number of lines, selects one given line and misses another with
probability at least 1/12. So λ such lists tell all lines apart. This replaces Lemma 9.1(a) and (b). -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ}

namespace References

theorem law_half {K : BinaryField u} (S : SBox K) (s : Fin 2) : (law fun a => S.1 a s) = unif K :=
  (law_equiv S.1 fun w : Word K => w s).trans (law_apply (K := fun _ => K) s)

/-- The list selects the line v and misses the line v'. -/
def Separates {W K : Type} {m : ℕ} (line : W → K) (v v' : K) (list : Fin m → W) : Prop :=
  (∃ l, line (list l) = v) ∧ ∀ l, line (list l) ≠ v'

theorem pr_separates {W K : Type} [Finite W] [Nonempty W] [Fintype K] [Nonempty K] {line : W → K}
    (uniform : law line = unif K) {m : ℕ} (quarter : Fintype.card K = 4 * m) {v v' : K} (ne : v ≠ v') :
    1 / 12 ≤ (unif (Fin m → W)).pr (Separates line v v') := by
  have pos : (1 : ℝ) ≤ m := by have := Fintype.card_pos (α := K); exact_mod_cast (by omega : 1 ≤ m)
  have misses (T : Finset K) : (unif (Fin m → W)).pr (fun list => ∀ l, line (list l) ∉ T) = (1 - #T / (4 * m)) ^ m := by
    rw [pr_unif_forall fun a => line a ∉ T, Law.pr_not, ← pr_law line (· ∈ T), uniform, pr_unif, filter_mem_eq_inter,
      univ_inter, quarter, Fintype.card_fin]
    push_cast
    rfl
  have one : 3 / 4 ≤ (unif (Fin m → W)).pr fun list => ∀ l, line (list l) ∉ ({v'} : Finset K) := by
    rw [misses, card_singleton, sub_eq_add_neg, Nat.cast_one]
    have : (1 / (4 * m) : ℝ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    exact le_trans (le_of_eq (by field_simp; ring)) (one_add_mul_le_pow (by linarith) m)
  have both : (unif (Fin m → W)).pr (fun list => ∀ l, line (list l) ∉ ({v, v'} : Finset K)) ≤ 2 / 3 := by
    rw [misses, card_pair ne]
    push_cast
    refine (Trials.one_sub_pow_le_exp ((div_le_one (by linarith)).2 (by linarith)) m).trans ?_
    rw [show (m * (2 / (4 * m)) : ℝ) = 1 / 2 by field_simp; ring, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1 / 2)]
  have := one.trans ((Law.pr_mono _ fun list h => ?_).trans
    (Law.pr_or_le _ (Separates line v v') fun list => ∀ l, line (list l) ∉ ({v, v'} : Finset K)))
  · linarith
  · simp only [mem_insert, mem_singleton, not_or] at h ⊢
    exact (Classical.em _).imp (⟨·, h⟩) fun none l => ⟨not_exists.1 none l, h l⟩

/-- The S-box at the word (1, 1) has a given half 0 with probability at most 2/h. -/
theorem pr_half_zero (K : BinaryField u) (pos : 0 < u) (s : Fin 2) : (unif (SBox K)).pr (fun S => S.1 1 s = 0) ≤ 2 / 2 ^ u := by
  have := SBox.pr_forall_mem K {1} (fun h => zero_ne_one (α := K) (congrFun (mem_singleton.1 h) 0))
    (le_trans (by simp) (Nat.le_self_pow pos.ne' 4)) fun _ => univ.filter fun w => w s = 0
  have zeros := pr_eq_of_unif (law_apply (K := fun _ : Fin 2 => K) s) 0
  rw [pr_unif, Fintype.card_fun, K.card, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul] at zeros
  push_cast at zeros
  rw [prod_singleton, mul_div_assoc, zeros, mul_one_div] at this
  simpa using this

end References

open References in
theorem exists_references (large : Large R D u) (C : Design D u) :
    ∃ references : Fin (seedLength R D u) → Finset (Word C.K), (∀ i, #(references i) ≤ 2 ^ u) ∧ (∀ i, 0 ∈ references i) ∧
      (unif (C.Key R)).pr (fun key => ¬Fingerprints references key) ≤ 2 / seedLength R D u := by
  have wide := large.wide
  have count : 4 * R * D ^ 2 ≤ D ^ 3 := by rw [pow_succ' D 2]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨m, quarter⟩ : 2 ^ 2 ∣ 2 ^ u := Nat.pow_dvd_pow 2 <| (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    le_trans (b := seedLength R D u) (by have := large.width_le; omega) (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _))
  let Blind (lists : Fin (seedLength R D u) → Fin m → Word C.K) (key : C.Key R) : Prop :=
    ∃ x : (Fin R × Cell D × Fin 2) × Word C.K, x.2 0 ≠ x.2 1 ∧
      ∀ i, ¬Separates (fun a => (key.layer x.1.1 x.1.2.1).1 a x.1.2.2) (x.2 0) (x.2 1) (lists i)
  let Stuck (key : C.Key R) : Prop := ∃ x : Fin R × Cell D × Fin 2, (key.layer x.1 x.2.1).1 1 x.2.2 = 0
  obtain ⟨lists, blind⟩ := Trials.fix_coins (fail := Blind) (ε := 1 / seedLength R D u) fun key => by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (3 * u)) fun x => ?_).trans ?_
    · by_cases same : x.2 0 = x.2 1
      · simp only [same, ne_eq, not_true, false_and, Law.pr, ite_false, Law.ex_const]
        positivity
      refine (Law.pr_mono _ fun _ => And.right).trans ?_
      rw [pr_unif_forall fun list => ¬Separates _ (x.2 0) (x.2 1) list, Law.pr_not, Fintype.card_fin]
      refine Trials.one_sub_pow_le (Law.pr_le_one _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left
        (pr_separates (law_half _ _) (C.K.card.trans quarter) same) (Nat.cast_nonneg _)))
      rw [mul_one_div, le_div_iff₀ (by norm_num)]
      have := large.mul_u_le
      exact_mod_cast (by omega : 3 * u * 12 ≤ seedLength R D u)
    · refine le_trans (le_of_eq ?_) (large.negligible (c := 2 * R * D ^ 2)
        (le_trans (Nat.mul_le_mul_right _ (by omega)) count) le_rfl)
      simp only [Fintype.card_prod, Fintype.card_fin, Design.card_cell, C.card_word]
      push_cast
      ring
  have stuck : (unif (C.Key R)).pr Stuck ≤ 1 / seedLength R D u := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 2 / 2 ^ u) fun x => ?_).trans
      (le_trans (le_of_eq ?_) (large.div_field_le count))
    · have uniform : (law fun key : C.Key R => key.layer x.1 x.2.1) = unif (SBox C.K) := by
        simp only [Design.Key.layer, dite_eq_left (Nat.lt_succ_of_lt x.1.2)]
        exact (law_comp (law_apply (K := fun _ => Layer D C.K) _) _).trans (law_apply (K := fun _ => SBox C.K) _)
      have := pr_half_zero C.K large.u_pos x.2.2
      rwa [← uniform, pr_law] at this
    · simp only [Fintype.card_prod, Fintype.card_fin, Design.card_cell]
      push_cast
      ring
  refine ⟨fun i => insert 0 (univ.image (lists i)), fun i => ?_, fun i => mem_insert_self _ _,
    ((Law.pr_mono _ fun key fails => ?_).trans (Law.pr_or_le _ (Blind lists) Stuck)).trans
      ((add_le_add blind stuck).trans (le_of_eq (by ring)))⟩
  · refine (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le |>.trans ?_)
    have := Nat.two_pow_pos u
    rw [card_univ, Fintype.card_fin]
    omega
  by_contra fine
  have separated (j) (stage : j < R) (β s) {v v' : C.K} (ne : v ≠ v') :
      ∃ i, Separates (fun a => (key.layer j β).1 a s) v v' (lists i) := by
    by_contra none
    exact fine (.inl ⟨((⟨j, stage⟩, β, s), ![v, v']), ne, not_exists.1 none⟩)
  have listed (i l) : lists i l ∈ insert 0 (univ.image (lists i)) := mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  refine fails ⟨fun j stage β s v => ?_, fun j stage c s v v' same => ?_,
    fun j stage c s zero => fine (.inr ⟨(⟨j, stage⟩, _, s), zero⟩)⟩
  · obtain ⟨i, ⟨l, hit⟩, _⟩ := separated j stage β s (v := v) (v' := v + 1) (by simp)
    exact ⟨i, _, listed i l, hit⟩
  · by_contra ne
    -- Every list has the reference 0, so we separate in the direction that misses a nonzero line.
    wlog nonzero : v' ≠ 0 generalizing v v'
    · exact this v' v same.symm (Ne.symm ne) fun h => ne (h.trans (not_not.1 nonzero).symm)
    obtain ⟨i, ⟨l, hit⟩, miss⟩ := separated j stage (C.spare j c 0) s ne
    obtain ⟨a, mem, line⟩ := (congrFun same i).mp ⟨_, listed i l, hit⟩
    rcases mem_insert.1 mem with rfl | mem
    · exact nonzero (by simpa using line.symm)
    · obtain ⟨l', _, rfl⟩ := mem_image.1 mem
      exact miss l' line

end ManyRounds
