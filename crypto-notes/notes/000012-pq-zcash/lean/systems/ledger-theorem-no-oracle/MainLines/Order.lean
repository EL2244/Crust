import Extraction.AllWitnesses
/-! The order lemma, proved on the tree. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
open Sys.Proof
variable {S : Sys}

/-- Whenever all queries of Derive on a stub were sampled with g = 0, they were sampled in order. -/
def Ordered (t : Tree S.Query S.Ans) (H : t.Run) : Prop :=
  ∀ π : S.Proof, π.trace ⊆ t.qlog H → π.trace.Sublist (t.qlog H)

theorem sublist_of_idx {α : Type} (L : List α) (f : ℕ → α) (idx : ℕ → ℕ) (n : ℕ)
    (h1 : ∀ i ≤ n, L[idx i]? = some (f i)) (h2 : ∀ i < n, idx i < idx (i + 1)) :
    ((List.range (n + 1)).map f).Sublist (L.take (idx n + 1)) := by
  induction n with
  | zero => rw [List.take_add_one, h1 0 le_rfl]; simp
  | succ n ih =>
    rw [List.take_add_one, h1 _ le_rfl, List.range_succ, List.map_append]
    refine List.Sublist.append ((ih (fun i hi => h1 i (by omega)) fun i hi => h2 i (by omega)).trans ?_) (by simp)
    exact (List.take_prefix_take_left (h2 n (by omega))).sublist

variable (t : Tree S.Query S.Ans)
/-- q' names the successor of q, and q is the query that Derive reaches from the entries of L. -/
def Heir (L : List (t.Fork × S.Ans)) (q q' : S.Query) : Prop :=
  ∃ π : S.Proof, ∃ i, q = π.q i ∧ q'.id = π.id ∧ q'.x = π.x ∧ q'.i = i + 1 ∧ q'.ds.tail = π.ds i ∧
    ∀ j < i, ∃ s, (s, π.lk j, π.ρ j) ∈ L ∧ t.qry s = π.q j

theorem heir_unique {H : t.Run} (hf : ((t.qlog H).map Prod.fst).Nodup) {q1 q2 q' : S.Query}
    (h1 : Heir t (t.log H) q1 q') (h2 : Heir t (t.log H) q2 q') : q1 = q2 := by
  obtain ⟨π, i, rfl, a1, a2, a3, a4, p⟩ := h1
  obtain ⟨π', i', rfl, b1, b2, b3, b4, p'⟩ := h2
  obtain rfl : i = i' := by omega
  have e1 := a1.symm.trans b1
  have e2 := a2.symm.trans b2
  have e3 := ds_down (a4.symm.trans b4)
  have all : ∀ j ≤ i, π.q j = π'.q j := by
    intro j
    induction j with
    | zero => intro h; simp only [q, e1, e2, e3 0 h]
    | succ j ih =>
      intro hj
      obtain ⟨a, ha, qa⟩ := p j hj
      obtain ⟨b, hb, qb⟩ := p' j hj
      have := congrArg (·.2.1) (Tree.log_inj hf ha hb (qa.trans ((ih (by omega)).trans qb.symm)))
      simp only at this
      simp only [q, e1, e2, e3 (j+1) hj, this]
  exact all i le_rfl

theorem unordered {H : t.Run} (h : ¬ Ordered t H) : ∃ e ∈ t.log H, ∃ e' ∈ (t.past e.1).toFinset,
    Heir t (t.past e.1) (t.qry e.1) (t.qry e'.1) ∧ (t.qry e'.1).lk = some e.2.1 := by
  unfold Ordered at h; push Not at h
  obtain ⟨π, sub, ns⟩ := h
  have : ∀ i, ∃ k : ℕ, i ≤ π.last → ∃ s, (t.log H)[k]? = some (s, π.lk i, π.ρ i) ∧ t.qry s = π.q i := by
    intro i
    by_cases hi : i ≤ π.last
    · obtain ⟨e, he, ee⟩ := List.mem_map.mp (sub (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
      exact ⟨k, fun _ => ⟨e.1, by rw [hk, ← (Prod.mk.inj ee).2], (Prod.mk.inj ee).1⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose idx hidx using this
  have pw : ∀ {a b : ℕ} {e e'}, a < b → (t.log H)[a]? = some e → (t.log H)[b]? = some e' → e ∈ t.past e'.1 := by
    intro a b e e' hab ha hb
    obtain ⟨ha', rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hb', rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact List.pairwise_iff_getElem.mp (t.pairwise_past H) a b ha' hb' hab
  have ex : ∃ i, i < π.last ∧ ¬ idx i < idx (i + 1) := by
    by_contra hc; push Not at hc
    refine ns ((sublist_of_idx _ _ idx _ (fun i hi => ?_) hc).trans (List.take_sublist _ _))
    obtain ⟨s, h1, h2⟩ := hidx i hi
    simp [Tree.qlog, h1, h2]
  obtain ⟨hi, hn⟩ := Nat.find_spec ex
  have hmin := fun j => Nat.find_min ex (m := j)
  generalize Nat.find ex = i at hi hn hmin
  have mono : ∀ k ≤ i, ∀ j < k, idx j < idx k := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      have h1 : idx k < idx (k + 1) := by by_contra hc; exact hmin k (by omega) ⟨by omega, hc⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      exacts [(ih (by omega) j h).trans h1, h1]
  obtain ⟨s, g1, g2⟩ := hidx i hi.le
  obtain ⟨s', g1', g2'⟩ := hidx (i + 1) hi
  have lt : idx (i + 1) < idx i := by
    refine lt_of_le_of_ne (not_lt.mp hn) fun e => ?_
    have : s' = s := congrArg Prod.fst (Option.some.inj (g1'.symm.trans (e ▸ g1)))
    have := congrArg Sys.Query.i (g2'.symm.trans (this ▸ g2))
    simp at this
  refine ⟨_, List.mem_of_getElem? g1, _, List.mem_toFinset.mpr (pw lt g1' g1), ⟨π, i, g2, ?_, ?_, ?_, ?_, fun j hj => ?_⟩, ?_⟩
  any_goals (simp only [g2']; rfl)
  obtain ⟨a, h1, h2⟩ := hidx j (by omega)
  exact ⟨a, pw (mono i le_rfl j hj) h1 g1, h2⟩

/-- The order lemma. -/
theorem order_lemma (hf : ∀ H, ((t.qlog H).map Prod.fst).Nodup) (Q : ℕ) (hQ : ∀ H, t.nq H ≤ Q) :
    (t.law S.oracle).P (fun H => ¬ Ordered t H) ≤ Q / Fintype.card S.Link := by
  let c : t.Fork → ℝ := fun s => ∑ e' ∈ (t.past s).toFinset, ind (Heir t (t.past s) (t.qry s) (t.qry e'.1))
  refine (Law.P_mono _ fun H => unordered t).trans ((t.union S.oracle fun s a => ∃ e' ∈ (t.past s).toFinset,
    Heir t (t.past s) (t.qry s) (t.qry e'.1) ∧ (t.qry e'.1).lk = some a.1).trans ?_)
  have l0 : (0 : ℝ) ≤ 1 / Fintype.card S.Link := by positivity
  have h1 : ∀ s, (S.oracle.law (t.qry s)).P (fun a => ∃ e' ∈ (t.past s).toFinset,
      Heir t (t.past s) (t.qry s) (t.qry e'.1) ∧ (t.qry e'.1).lk = some a.1) ≤ c s * (1 / Fintype.card S.Link) := by
    intro s
    refine (Law.P_exists _ _ _).trans ?_
    rw [sum_mul]; refine sum_le_sum fun e' _ => ?_
    simp only [Law.P, ind_and, Law.E_mul, Sys.oracle, Law.E_prod, Law.E_const]
    refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
    cases (t.qry e'.1).lk with
    | none => simp [ind, Law.E_const]
    | some k => simp only [Option.some.injEq, eq_comm (a := k)]; exact (Law.P_uniform_eq k).le
  refine (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (t.reach_nonneg _ s)).trans ?_
  have e := t.lift_ans S.oracle fun s _ => c s
  simp only [Law.E_const] at e
  simp only [← mul_assoc, ← sum_mul, ← e]
  rw [div_eq_mul_one_div (Q : ℝ)]
  refine mul_le_mul_of_nonneg_right (Law.E_le _ fun H => ?_) l0
  have nd : (t.log H).Nodup := List.Nodup.of_map _ (List.Nodup.of_map _ (hf H))
  rw [← List.sum_toFinset _ nd]
  have h2 : ∀ e ∈ (t.log H).toFinset, c e.1 ≤ ∑ e' ∈ (t.log H).toFinset, ind (Heir t (t.log H) (t.qry e.1) (t.qry e'.1)) := by
    intro e he
    have sub := t.past_sub H e (List.mem_toFinset.mp he)
    refine (sum_le_sum fun e' _ => ind_mono ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun x hx => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx))) fun _ _ _ => ind_nonneg _)
    rintro ⟨π, i, a0, a1, a2, a3, a4, p⟩
    exact ⟨π, i, a0, a1, a2, a3, a4, fun j hj => (p j hj).imp fun s hs => ⟨sub hs.1, hs.2⟩⟩
  refine (sum_le_sum h2).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun e' _ => ?_).trans ?_
  · rw [sum_ind]
    refine Nat.cast_le_one.mpr (card_le_one.mpr fun a ha b hb => ?_)
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    exact Tree.log_inj (hf H) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) (heir_unique t (hf H) ha' hb')
  · rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (List.toFinset_card_le _).trans ((t.log_length H).trans (hQ H))
end TapeTheorems
