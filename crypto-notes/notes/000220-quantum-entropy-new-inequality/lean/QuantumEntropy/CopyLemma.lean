import QuantumEntropy.Penalty
import QuantumEntropy.SecondSample

/-!
# The approximate copy lemma (Theorem 2.2)

With enough spares, every set of labels can have systems of its own. For four labels the lemma gives an inequality on 72 systems.
-/

noncomputable section
namespace QuantumEntropy
open Finset

/-- The layout of Section 6.1. A label lies in 2^(q−1) sets, so the sets J_W can be disjoint. -/
def disjointLayout {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) {s : ℕ} (hs : s = 2 ^ (Fintype.card V - 1) + 1) :
    Layout (fun _ => s) B univ := by
  let others (v : V) := (univ.erase v).powerset
  have mem (W : Finset V) (v : V) : W.erase v ∈ others v := mem_powerset.2 (erase_subset_erase v (subset_univ W))
  let slot (W : Finset V) (v : V) : ℕ := (others v).equivFin ⟨_, mem W v⟩ + 1
  have range (W v) : 1 ≤ slot W v ∧ slot W v < s := by
    have := ((others v).equivFin ⟨_, mem W v⟩).2.trans_eq
      (by rw [card_powerset, card_erase_of_mem (mem_univ v), card_univ] : _ = 2 ^ (Fintype.card V - 1))
    simp only [slot]
    omega
  have different {W W' v} (hv : v ∈ W) (hv' : v ∈ W') (same : slot W v = slot W' v) : W = W' := by
    have := congrArg (insert v ·.1) ((others v).equivFin.injective (Fin.ext (Nat.succ_injective same)))
    simpa only [insert_erase hv, insert_erase hv'] using this
  clear_value slot
  clear mem hs others
  refine ⟨slot, fun W _ v _ => by have := range W v; omega, ?_, fun _ _ => mem_univ _⟩
  have outside (W : Finset V) : Disjoint (names univ (wholeIndex (fun _ => s) B)) (names W (slot W)) := by
    unfold wholeIndex
    sets [= mem_names]
  have inside : names B (fun _ => s + 2) ⊆ names univ (wholeIndex (fun _ => s) B) := by
    unfold wholeIndex
    sets [= mem_names]
  refine .insert (.insert (forall_mem_image.2 fun W _ => forall_mem_image.2 fun W' _ => ?_)
    (forall_mem_image.2 fun W _ => .inr (outside W)))
    ((forall_mem_insert _ _ _).2 ⟨.inl inside, forall_mem_image.2 fun W _ => .inr ((outside W).mono_left inside)⟩)
  by_cases same : W = W'
  · exact .inl (same ▸ subset_rfl)
  · exact .inr (.inr (disjoint_left.2 fun p hp hp' =>
      same (different (mem_names.1 hp).1 (mem_names.1 hp').1 ((mem_names.1 hp).2.symm.trans (mem_names.1 hp').2))))

theorem approximate_copy_lemma : ApproximateCopyLemma := by
  rintro V _ _ _ B _ s rfl rfl labels hs ρ ε err copies above
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : 2 ^ 1 ≤ 2 ^ (Fintype.card V - 1) := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨N, ω, pos, sample⟩ :=
    exists_secondSample (disjointLayout B hs) (fun _ => rfl) (fun _ => by omega) (fun _ => le_rfl) ρ copies above
  have union (X Y : Finset V) : unprimed X ∪ unprimed Y = unprimed (X ∪ Y) := (image_union X Y).symm
  refine ⟨N, ω, pos, fun X _ Y _ => union X Y ▸ sample.first _ (mem_univ _),
    fun X hX Y hY => sample.second X hX Y hY (mem_univ _), ?_⟩
  have independent := sample.independent
  simp only [condInfo, condEntropy, sub_div, union, show Bᶜ ∪ B = univ by sets] at independent ⊢
  linarith [(abs_le.1 (sample.first univ (mem_univ _))).2, (abs_le.1 (sample.first B (mem_univ _))).1]

/-! ## Four labels -/

open Label Sum in
/-- **The three parts of the copy lemma give the inequality of Zhang and Yeung, with errors**, by Lemma 2.1 with a′ as the fifth
system. The first sample costs 14 errors, the second 48 and their independence 36. -/
theorem zhangYeung_of_three_parts {S : Finset (Label ⊕ Label) → ℝ} {h : Finset Label → ℝ} {err : ℝ} (basic : Basic S)
    (first : ∀ X ⊆ {a, b}, ∀ Y ⊆ {c, d}, |S (unprimed X ∪ unprimed Y) - h (X ∪ Y)| ≤ err)
    (second : ∀ X ⊆ {a, b}, ∀ Y ⊆ {c, d}, |S (primed X ∪ unprimed Y) - h (X ∪ Y)| ≤ (4 * Y.card + 1) * err)
    (third : condInfo S (unprimed {a, b}) (primed {a, b}) (unprimed {c, d}) ≤ 12 * err) : 0 ≤ ZY h a b c d + 98 * err := by
  have five := basic.five_systems (a := inl a) (b := inl b) (c := inl c) (d := inl d) (e := inr a) (by decide)
  have less := basic.condEntropy_anti (X := {inl a, inl b}) (Y := {inr a} ∪ {inl c, inl d})
    (J := primed {a, b} ∪ unprimed {c, d}) (by decide) (by decide)
  have one (X Y : Finset Label) (sub : X ⊆ {a, b} ∧ Y ⊆ {c, d} := by decide) := abs_le.1 (first X sub.1 Y sub.2)
  have two (Y : Finset Label) (sub : Y ⊆ {c, d} := by decide) := abs_le.1 (second {a} (by decide) Y sub)
  have parts := And.intro (one {a, b} ∅) <| And.intro (one ∅ {c}) <| And.intro (one ∅ {d}) <| And.intro (one ∅ {c, d}) <|
    And.intro (one {a} {c}) <| And.intro (one {a} {d}) <| And.intro (one {b} {c}) <| And.intro (one {b} {d}) <|
    And.intro (one {a} {c, d}) <| And.intro (one {b} {c, d}) <|
    And.intro (two ∅) <| And.intro (two {c}) <| And.intro (two {d}) (two {c, d})
  simp only [primed, unprimed, image_insert, image_singleton, image_empty, card_empty, card_singleton,
    show ({c, d} : Finset Label).card = 2 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at parts less third
  simp only [ZY, info, condInfo, condEntropy, union_empty, empty_union] at five parts less third ⊢
  simp only [insert_eq, union_assoc, union_comm, union_left_comm] at five parts less third ⊢
  casesm* _ ∧ _
  linarith

open Label in
/-- **The inequality on 72 systems** (end of Section 2.2), from the copy lemma with four labels. -/
theorem inequality_of_copy_lemma (ρ : State (Families fun _ : Label => 18)) :
    0 ≤ ZY ρ.entropy ⟨a, 0⟩ ⟨b, 0⟩ ⟨c, 0⟩ ⟨d, 0⟩ + 98 * 708 * penalty ρ.entropy := by
  refine le_of_forall_pos_le_add fun slack pos => ?_
  obtain ⟨N, ω, -, first, second, third⟩ := approximate_copy_lemma Label {a, b} {c, d} 4 9 (by decide) rfl (by decide) rfl ρ
    (penalty ρ.entropy) (708 * penalty ρ.entropy + slack / 98) (penalty_dominates _ _ (by decide) ρ).2 (by push_cast; linarith)
  have basic : Basic (ω.entropy · / N) := by simpa only [inv_mul_eq_div] using ω.basic.smul (inv_nonneg.2 N.cast_nonneg)
  have names (W : Finset Label) : originals W = W.image fun v => (⟨v, 0⟩ : Families fun _ : Label => 18) := by
    revert W
    decide +kernel
  have bound := zhangYeung_of_three_parts (h := fun W => ρ.entropy (originals W)) basic first second (by
    rw [show ({c, d} : Finset Label).card = 2 from rfl] at third
    simp only [condInfo, condEntropy, sub_div] at third ⊢
    exact third.trans_eq (by norm_num))
  simp only [names, ZY, info, condInfo, condEntropy, image_union, image_singleton, image_empty] at bound ⊢
  linarith

end QuantumEntropy
