import OneKey.Game.Advantage
import OneKey.Game.History
import Shared.Cryptography.Ideal.Transcripts

/-!
# The H-coefficient technique

The output of a distinguisher is a function of its history, and a history occurs exactly when the permutations contain its
entries. So the advantage is small if few histories are much less likely in the real world than in the ideal world.
-/

noncomputable section
namespace OneKey
open Cryptography Equiv Finset

variable {ι X K K' : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- `qe` queries to the cipher and `qp` to each public permutation. -/
def budgets (qe qp : ℕ) : Option ι → ℕ
  | none => qe
  | some _ => qp

/-- The probability of a history in the real world, for a fixed key, divided by its probability in the ideal world. -/
def ratio (cipher : (ι → Perm X) → Perm X) (h : History (Option ι) X) : ℝ :=
  (Fintype.card X).descFactorial #(table h (none, true)) *
    ((unif (ι → Perm X)).pr fun P =>
      (∀ i, Contains (P i) (table h (some i, true))) ∧ Contains (cipher P) (table h (none, true))) /
    (unif (ι → Perm X)).pr fun P => ∀ i, Contains (P i) (table h (some i, true))

/-- By how much the ratio falls short of 1. -/
def deficit (cipher : (ι → Perm X) → Perm X) (h : History (Option ι) X) : ℝ := max 0 (1 - ratio cipher h)

theorem deficit_le_one (cipher : (ι → Perm X) → Perm X) (h : History (Option ι) X) : deficit cipher h ≤ 1 :=
  max_le zero_le_one (sub_le_self _
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg _ _)) (Law.pr_nonneg _ _)))

omit [Fintype ι] [Fintype X] in
/-- A distinguisher runs in the same way in every world that agrees with its history. -/
private theorem same_run {α : Type} {ω ω' : World ι X} (D : QueryAlg (ι × Bool × X) X α) {h : History ι X}
    (c : Consistent ω h) (c' : Consistent ω' (extend ω D h)) :
    extend ω' D h = extend ω D h ∧ D.run ω'.answers = D.run ω.answers := by
  induction D generalizing h with
  | ret => exact ⟨rfl, rfl⟩
  | ask q next ih =>
    obtain ⟨i, d, x⟩ := q
    rw [extend] at c'
    have sofar := fun s hs => c' s (subset_extend _ _ _ hs)
    have answer : ω'.perm (i, d) x = ω.perm (i, d) x := by
      split_ifs at sofar with old
      · exact Consistent.contains sofar _ _ ((c.contains _).mem_of_mem_inputs old)
      · exact sofar _ List.mem_cons_self
    simp only [extend, QueryAlg.run, World.answers, answer]
    refine ih _ ?_ c'
    split_ifs
    exacts [c, List.forall_mem_cons.2 ⟨rfl, c⟩]

omit [Fintype ι] [Fintype X] in
/-- A history occurs exactly when the permutations contain its entries. -/
theorem history_eq_iff {α : Type} (D : QueryAlg (ι × Bool × X) X α) (ω ω' : World ι X) :
    history D ω' = history D ω ↔ ∀ i, Contains (ω' i) (table (history D ω) (i, true)) := by
  refine ⟨fun eq i => eq ▸ (consistent_history D ω').contains (i, true), fun known => ?_⟩
  refine (same_run D (h := []) (by simp [Consistent]) ?_).1
  rintro ⟨⟨i, _ | _⟩, x, y⟩ hs
  · exact (symm_apply_eq _).2 (known i (y, x) (mem_table.2 (.inr hs))).symm
  · exact known i (x, y) (mem_table.2 (.inl hs))

omit [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] in
theorem oracle_eq_answers (ω : World (Option ι) X) : (oracle (ω none) fun i => ω (some i)) = ω.answers := by
  funext ⟨i, d, x⟩
  cases i <;> cases d <;> rfl

omit [DecidableEq ι] [DecidableEq X] in
/-- The ideal world is a uniform world. -/
theorem ex_idealWorld (φ : (Query ι X → X) → ℝ) : idealWorld.ex φ = (unif (World (Option ι) X)).ex fun ω => φ ω.answers := by
  simp only [← oracle_eq_answers]
  refine Eq.trans ?_
    (ex_unif_equiv (Equiv.piOptionEquivProd (β := fun _ : Option ι => Perm X)) fun w => φ (oracle w.1 w.2)).symm
  rw [← unif_prod_unif]
  rfl

/-- The expectation method, for a fixed key. -/
private theorem advantage_le_deficit (cipher : (ι → Perm X) → Perm X) (D : QueryAlg (Query ι X) X Bool) :
    |((unif (ι → Perm X)).pr fun P => D.run (oracle (cipher P) P) = true) - idealWorld.pr (D.run · = true)| ≤
      (unif (World (Option ι) X)).ex fun ω => deficit cipher (history D ω) := by
  let world (E : Perm X) (P : ι → Perm X) : World (Option ι) X := fun i => i.elim E P
  have split (F : Perm X → (ι → Perm X) → Prop) : ((unif (World (Option ι) X)).pr fun ω => F (ω none) fun i => ω (some i)) =
      ((unif (Perm X)).prod (unif (ι → Perm X))).pr fun w => F w.1 w.2 := by
    rw [unif_prod_unif]
    exact pr_unif_equiv (Equiv.piOptionEquivProd (β := fun _ : Option ι => Perm X)) fun w => F w.1 w.2
  let accepts (ω : World (Option ι) X) := D.run (oracle (ω none) fun i => ω (some i)) = true
  have decided (ω) : (∃ ω', history D ω' = history D ω ∧ accepts ω') ↔ accepts ω := by
    refine ⟨fun ⟨ω', eq, yes⟩ => ?_, fun yes => ⟨ω, rfl, yes⟩⟩
    have c : Consistent ω' (history D ω) := eq ▸ consistent_history D ω'
    simpa only [accepts, oracle_eq_answers, (same_run D (ω := ω) (h := []) (by simp [Consistent]) c).2] using yes
  have close := close_of_mass_ratio (real := (law fun P => world (cipher P) P).map (history D))
    (ideal := (unif _).map (history D)) (g := deficit cipher) (fun _ _ => le_max_left _ _) (fun _ occurs => ?_)
    fun h => ∃ ω', history D ω' = h ∧ accepts ω'
  · rw [Law.pr_map, Law.pr_map, Law.pr_congr _ decided, Law.pr_congr _ decided,
      split fun E P => D.run (oracle E P) = true] at close
    exact close
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 occurs
  simp only [Law.mass, Law.pr_map]
  have c := consistent_history D ω
  have pos : 0 < (unif (ι → Perm X)).pr fun P => ∀ i, Contains (P i) (table (history D ω) (some i, true)) :=
    pr_unif_pos ⟨fun i => ω (some i), fun i => c.contains (some i, true)⟩
  have hE := (c.contains (none, true)).isPartialPerm
  have desc := (Nat.cast_pos (α := ℝ)).2 (Nat.descFactorial_pos.2 hE.card_le)
  refine (mul_le_mul_of_nonneg_right (sub_le_comm.1 (le_max_right 0 (1 - ratio cipher (history D ω))))
    (Law.pr_nonneg _ _)).trans (le_of_eq ?_)
  simp only [history_eq_iff, Option.forall, pr_law]
  rw [split fun E P => Contains E (table (history D ω) (none, true)) ∧
      ∀ i, Contains (P i) (table (history D ω) (some i, true)),
    Law.pr_prod_and _ _ (Contains · (table (history D ω) (none, true)))
      fun P : ι → Perm X => ∀ i, Contains (P i) (table (history D ω) (some i, true)),
    pr_contains hE, ratio, show ∀ a b c : ℝ, 0 < a → 0 < c → a * b / c * (1 / a * c) = b by intros; field_simp]
  exacts [Law.pr_congr _ fun P => and_comm, desc, pos]

variable {key : Law K} {cipher : K → (ι → Perm X) → Perm X} {qe qp : ℕ} {ε : ℝ}

/-- **The expectation method** (Lemma 7.2). The advantage is at most the expected deficit in the ideal world. -/
theorem Adv_le_of_deficit (h : ∀ D : QueryAlg (Query ι X) X Bool, Within D (budgets qe qp) →
      ((unif (World (Option ι) X)).ex fun ω => key.ex fun k => deficit (cipher k) (history D ω)) ≤ ε) :
    Adv key cipher qe qp ≤ ε := by
  refine Adv_le_iff.2 fun D hD => le_trans ?_ (h D (Option.forall.2 hD))
  rw [Law.ex_comm]
  refine le_trans (le_of_eq ?_) (key.abs_ex_sub_le fun k => advantage_le_deficit (cipher k) D)
  rw [Law.ex_const]
  rfl

/-- The public permutations alone reveal nothing. -/
theorem Adv_zero : Adv key cipher 0 qp = 0 := by
  refine Adv_nonneg.antisymm' (Adv_le_of_deficit fun D hD => Law.ex_le_const _ fun ω => Law.ex_le_const _ fun k => ?_)
  have empty : table (history D ω) (none, true) = ∅ := card_eq_zero.1 (Nat.le_zero.1 (hD.card_table_le ω _))
  have pos : 0 < (unif (ι → Perm X)).pr fun P => ∀ i, Contains (P i) (table (history D ω) (some i, true)) :=
    pr_unif_pos ⟨fun i => ω (some i), fun i => (consistent_history D ω).contains (some i, true)⟩
  have vacuous (π : Perm X) : Contains π ∅ := by simp [Contains]
  simp [deficit, ratio, empty, vacuous, pos.ne']

end OneKey
