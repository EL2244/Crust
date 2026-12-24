import Extraction.Basic
/-! One tape: the list, the filter, the exchange lemma, the reading costs and the chain step of the extractor's error bound. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

inductive Verdict (V : Type) where
  | pass
  | fail (others : Finset V)
  | undecided

section defs
variable {Ω V : Type} (val : Ω → Option V) (K : ℕ)

/-- The first K distinct values on the tape; S holds those seen so far. -/
noncomputable def lst : Finset V → List Ω → Finset V
  | S, [] => S
  | S, a :: l => if K ≤ S.card then S else lst (S ∪ (val a).toFinset) l

/-- Filter for u: pass when u comes, fail when K other values have come, undecided if the tape ends. -/
noncomputable def filt (u : V) : Finset V → List Ω → Verdict V
  | S, [] => if K ≤ S.card then .fail S else .undecided
  | S, a :: l => if K ≤ S.card then .fail S else
      if val a = some u then .pass else filt u (S ∪ (val a).toFinset) l

/-- Number of draws that the filter reads. -/
noncomputable def fReads (u : V) : Finset V → List Ω → ℕ
  | _, [] => 0
  | S, a :: l => if K ≤ S.card then 0 else
      1 + if val a = some u then 0 else fReads u (S ∪ (val a).toFinset) l

variable (pos : Ω → Finset ℕ)
/-- Positions opened by the draws of value u. A_j is opened u (tape.take j). -/
noncomputable def opened (u : V) : List Ω → Finset ℕ
  | [] => ∅
  | a :: l => (if val a = some u then pos a else ∅) ∪ opened u l

/-- Number of draws that the extractor reads: the filter, then after a pass on to the first j with
W ⊆ A_j (or to the end of the tape). -/
noncomputable def eReads (u : V) (W : Finset ℕ) (l : List Ω) : ℕ :=
  if filt val K u ∅ l = .pass then
    sInf {j | fReads val K u ∅ l ≤ j ∧ (W ⊆ opened val pos u (l.take j) ∨ j = l.length)}
  else fReads val K u ∅ l

/-- Draw j of the tape is itself new. -/
def NewAt (New : List Ω → Ω → Prop) (l : List Ω) (j : ℕ) : Prop := ∃ a, l[j]? = some a ∧ New (l.take j) a
end defs

section path
variable {Ω V : Type} (val : Ω → Option V) (K : ℕ) (pos : Ω → Finset ℕ) (u : V)

theorem sub_lst (l : List Ω) : ∀ S : Finset V, S ⊆ lst val K S l := by
  induction l with
  | nil => intro S; exact Subset.rfl
  | cons a l ih => intro S; simp only [lst]; split_ifs; exacts [Subset.rfl, subset_union_left.trans (ih _)]
theorem lst_card' (l : List Ω) : ∀ S : Finset V, S.card ≤ K → (lst val K S l).card ≤ K := by
  induction l with
  | nil => intro S h; exact h
  | cons a l ih =>
    intro S h; simp only [lst]; split_ifs with hK
    · exact h
    · refine ih _ (le_trans (card_union_le _ _) ?_)
      cases val a <;> simp <;> omega
theorem lst_card (l : List Ω) : (lst val K ∅ l).card ≤ K := lst_card' val K l ∅ (by simp)
theorem pass_iff' (l : List Ω) : ∀ S : Finset V, u ∉ S → (filt val K u S l = .pass ↔ u ∈ lst val K S l) := by
  induction l with
  | nil => intro S h; simp only [filt, lst]; split_ifs <;> simp [h]
  | cons a l ih =>
    intro S h
    by_cases hK : K ≤ S.card
    · simp [filt, lst, hK, h]
    · by_cases hv : val a = some u
      · simp only [filt, lst, hK, if_false, if_pos hv, true_iff]
        exact sub_lst val K l _ (by simp [hv])
      · simp only [filt, lst, hK, hv, if_false]; exact ih _ (by simp [h, hv])
/-- The filter passes exactly when u is listed. -/
theorem pass_iff (l : List Ω) : filt val K u ∅ l = .pass ↔ u ∈ lst val K ∅ l := pass_iff' val K u l ∅ (by simp)
theorem fail_spec' (l : List Ω) : ∀ S T : Finset V, u ∉ S → filt val K u S l = .fail T →
    K + 1 ≤ (insert u T).card ∧ ∀ v ∈ T, v ∈ S ∨ ∃ a ∈ l.take (fReads val K u S l), val a = some v := by
  induction l with
  | nil =>
    intro S T hu h; by_cases hK : K ≤ S.card <;> simp [filt, hK] at h
    subst h; exact ⟨by rw [card_insert_of_notMem hu]; omega, fun v hv => Or.inl hv⟩
  | cons a l ih =>
    intro S T hu h
    by_cases hK : K ≤ S.card
    · simp [filt, hK] at h; subst h
      exact ⟨by rw [card_insert_of_notMem hu]; omega, fun v hv => Or.inl hv⟩
    · by_cases hv : val a = some u
      · simp [filt, hK, hv] at h
      · simp only [filt, hK, hv, if_false] at h
        obtain ⟨h1, h2⟩ := ih _ T (by simp [hu, hv]) h
        refine ⟨h1, fun v hvT => ?_⟩
        simp only [fReads, hK, hv, if_false, add_comm 1, List.take_succ_cons]
        rcases h2 v hvT with h3 | ⟨b, hb, h3⟩
        · rcases mem_union.mp h3 with h4 | h4
          · exact Or.inl h4
          · exact Or.inr ⟨a, by simp, by simpa using h4⟩
        · exact Or.inr ⟨b, by simp [hb], h3⟩
/-- A failure holds K values besides u, each from a draw that was read. -/
theorem fail_spec (l : List Ω) (T : Finset V) (h : filt val K u ∅ l = .fail T) :
    K + 1 ≤ (insert u T).card ∧ ∀ v ∈ T, ∃ a ∈ l.take (fReads val K u ∅ l), val a = some v := by
  obtain ⟨h1, h2⟩ := fail_spec' val K u l ∅ T (by simp) h
  exact ⟨h1, fun v hv => (h2 v hv).resolve_left (by simp)⟩
theorem fReads_le (l : List Ω) : ∀ S, fReads val K u S l ≤ l.length := by
  induction l with
  | nil => intro S; simp [fReads]
  | cons a l ih => intro S; have := ih (S ∪ (val a).toFinset); simp only [fReads, List.length_cons]; split_ifs <;> omega
theorem undecided_reads (l : List Ω) : ∀ S, filt val K u S l = .undecided → fReads val K u S l = l.length := by
  induction l with
  | nil => intro S _; rfl
  | cons a l ih =>
    intro S h; simp only [filt, fReads, List.length_cons] at h ⊢
    split_ifs at h ⊢; rw [ih _ h]; omega

theorem mem_opened (p : ℕ) (l : List Ω) : p ∈ opened val pos u l ↔ ∃ a ∈ l, val a = some u ∧ p ∈ pos a := by
  induction l with
  | nil => simp [opened]
  | cons a l ih => by_cases h : val a = some u <;> simp [opened, ih, h]
theorem opened_mono (l : List Ω) {i j : ℕ} (h : i ≤ j) :
    opened val pos u (l.take i) ⊆ opened val pos u (l.take j) := by
  intro p; simp only [mem_opened]; rintro ⟨a, ha, h'⟩
  exact ⟨a, (List.take_prefix_take_left h).subset ha, h'⟩
theorem eReads_spec (W : Finset ℕ) (l : List Ω) (h : filt val K u ∅ l = .pass) :
    W ⊆ opened val pos u (l.take (eReads val K pos u W l)) ∨ eReads val K pos u W l = l.length := by
  unfold eReads; rw [if_pos h]
  exact (Nat.sInf_mem (s := {j | fReads val K u ∅ l ≤ j ∧ (W ⊆ opened val pos u (l.take j) ∨ j = l.length)})
    ⟨l.length, fReads_le val K u l ∅, Or.inr rfl⟩).2

theorem lst_full (l : List Ω) (S : Finset V) (h : K ≤ S.card) : lst val K S l = S := by
  cases l <;> simp [lst, h]
theorem lst_append (l l' : List Ω) : ∀ S, lst val K S (l ++ l') = lst val K (lst val K S l) l' := by
  induction l with
  | nil => intro S; rfl
  | cons a l ih =>
    intro S; simp only [List.cons_append, lst]; split_ifs with h
    · rw [lst_full val K l' S h]
    · exact ih _
theorem mem_lst_src (l : List Ω) : ∀ S, u ∈ lst val K S l → u ∈ S ∨ ∃ a ∈ l, val a = some u := by
  induction l with
  | nil => intro S h; exact Or.inl h
  | cons a l ih =>
    intro S h; simp only [lst] at h; split_ifs at h
    · exact Or.inl h
    · rcases ih _ h with h | ⟨b, hb, h⟩
      · rcases mem_union.mp h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, by simp, by simpa using h⟩
      · exact Or.inr ⟨b, by simp [hb], h⟩
/-- While the filter reads, u has not come and the list has room. -/
theorem lt_fReads (l : List Ω) : ∀ S j, j < fReads val K u S l →
    (lst val K S (l.take j)).card < K ∧ ∀ a ∈ l.take j, val a ≠ some u := by
  induction l with
  | nil => intro S j h; simp [fReads] at h
  | cons a l ih =>
    intro S j h
    by_cases hK : K ≤ S.card
    · simp [fReads, hK] at h
    · cases j with
      | zero => simpa [lst] using hK
      | succ j =>
        by_cases hv : val a = some u
        · simp [fReads, hK, hv] at h
        · simp only [fReads, hK, hv, if_false] at h
          obtain ⟨h1, h2⟩ := ih (S ∪ (val a).toFinset) j (by omega)
          simp only [List.take_succ_cons, lst, hK, if_false, List.mem_cons]
          exact ⟨h1, by rintro b (rfl | hb); exacts [hv, h2 b hb]⟩
theorem pass_take (l : List Ω) : ∀ S j, filt val K u S l = .pass → fReads val K u S l ≤ j →
    u ∈ lst val K S (l.take j) := by
  induction l with
  | nil => intro S j h; simp only [filt] at h; split_ifs at h
  | cons a l ih =>
    intro S j h hj
    by_cases hK : K ≤ S.card
    · simp [filt, hK] at h
    · cases j with
      | zero => simp [fReads, hK] at hj
      | succ j =>
        simp only [List.take_succ_cons, lst, hK, if_false]
        by_cases hv : val a = some u
        · exact sub_lst val K _ _ (by simp [hv])
        · simp only [filt, fReads, hK, hv, if_false] at h hj
          exact ih _ j h (by omega)

/-- A run is new for the extractor: its value is listed or the list has room, and it opens a position
outside the current set of its value. -/
def New (pre : List Ω) (a : Ω) : Prop :=
  ∃ u, val a = some u ∧ (u ∈ lst val K ∅ pre ∨ (lst val K ∅ pre).card < K) ∧ ¬ pos a ⊆ opened val pos u pre

theorem new_of_lt_fReads (H : Ω) (hv : val H = some u) (hne : (pos H).Nonempty) (l : List Ω) (j : ℕ)
    (h : j < fReads val K u ∅ l) : j < l.length ∧ New val K pos (l.take j) H := by
  obtain ⟨h1, h2⟩ := lt_fReads val K u l ∅ j h
  refine ⟨h.trans_le (fReads_le val K u l ∅), u, hv, Or.inr h1, fun hs => ?_⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, ha, h3, _⟩ := (mem_opened val pos u p _).mp (hs hp)
  exact h2 a ha h3
theorem new_of_lt_eReads (H : Ω) (hv : val H = some u) (hne : (pos H).Nonempty) (l : List Ω) (j : ℕ)
    (h : j < eReads val K pos u (pos H) l) : j < l.length ∧ New val K pos (l.take j) H := by
  by_cases hf : j < fReads val K u ∅ l
  · exact new_of_lt_fReads val K pos u H hv hne l j hf
  · unfold eReads at h; split_ifs at h with hp
    · have h1 := Nat.notMem_of_lt_sInf h
      have hm : l.length ∈ {j | fReads val K u ∅ l ≤ j ∧ (pos H ⊆ opened val pos u (l.take j) ∨ j = l.length)} :=
        ⟨fReads_le val K u l ∅, Or.inr rfl⟩
      refine ⟨h.trans_le (Nat.sInf_le hm), u, hv, Or.inl (pass_take val K u l ∅ j hp (by omega)), fun hs => ?_⟩
      exact h1 ⟨by omega, Or.inl hs⟩
    · exact absurd h hf
omit u in
/-- A tape has at most Kℓ new draws. -/
theorem new_count (ℓ : ℕ) (hpos : ∀ a, pos a ⊆ range ℓ) (l : List Ω) :
    #{j ∈ range l.length | NewAt (New val K pos) l j} ≤ K * ℓ := by
  have : ∀ j : ℕ, ∃ x : Option V × ℕ, (∃ a, l[j]? = some a ∧ New val K pos (l.take j) a) →
      ∃ a u, x.1 = some u ∧ l[j]? = some a ∧ val a = some u ∧ u ∈ lst val K ∅ l ∧ x.2 ∈ pos a ∧
        x.2 ∉ opened val pos u (l.take j) := by
    intro j
    by_cases h : ∃ a, l[j]? = some a ∧ New val K pos (l.take j) a
    · obtain ⟨a, ha, u, hv, h1, h2⟩ := h
      obtain ⟨p, hp, hp'⟩ := not_subset.mp h2
      refine ⟨(some u, p), fun _ => ⟨a, u, rfl, ha, hv, ?_, hp, hp'⟩⟩
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      rw [← List.take_append_drop j l, lst_append, List.drop_eq_getElem_cons hj]
      rcases h1 with h1 | h1
      · exact sub_lst val K _ _ h1
      · simp only [lst, not_le.mpr h1, if_false]; exact sub_lst val K _ _ (by simp [hv])
    · exact ⟨(none, 0), fun h' => absurd h' h⟩
  choose x hx using this
  have key : ∀ i j, i < j → (∃ a, l[i]? = some a ∧ New val K pos (l.take i) a) →
      (∃ a, l[j]? = some a ∧ New val K pos (l.take j) a) → x i ≠ x j := by
    intro i j hij hi hj e
    obtain ⟨a, u, e1, ha, hv, -, hp, -⟩ := hx i hi
    obtain ⟨b, u', e2, -, -, -, -, hp'⟩ := hx j hj
    rw [← e] at e2 hp'; obtain rfl : u = u' := Option.some.inj (e1.symm.trans e2)
    refine hp' ((mem_opened val pos u _ _).mpr ⟨a, ?_, hv, hp⟩)
    exact List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt hij, ha]⟩
  refine (card_le_card_of_injOn (t := ((lst val K ∅ l).image some) ×ˢ range ℓ) x ?_ ?_).trans ?_
  · intro j hj
    obtain ⟨a, u, e1, -, -, hu, hp, -⟩ := hx j (mem_filter.mp hj).2
    exact mem_product.mpr ⟨mem_image.mpr ⟨u, hu, e1.symm⟩, hpos a hp⟩
  · intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (key i j h (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    · exact h
    · exact absurd e.symm (key j i h (mem_filter.mp hj).2 (mem_filter.mp hi).2)
  · rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (lst_card val K l))
end path

section mean
variable {Ω V : Type} [Fintype Ω] (μ : Law Ω) (val : Ω → Option V) (K : ℕ) (pos : Ω → Finset ℕ)

theorem exchange_eq (n : ℕ) : ∀ New : List Ω → Ω → Prop,
    μ.E (fun H => μ.Ex n fun l => ∑ j ∈ range n, ind (New (l.take j) H)) =
    μ.Ex n fun l => ∑ j ∈ range n, ind (∃ a, l[j]? = some a ∧ New (l.take j) a) := by
  induction n with
  | zero => intro New; simp [Law.Ex_zero, Law.E_const]
  | succ n ih =>
    intro New
    simp only [Law.Ex_succ, sum_range_succ', List.take_succ_cons, List.take_zero, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, exists_eq_left', Law.Ex_add, Law.Ex_const, Law.E_add, Law.E_const]
    rw [μ.E_comm μ]
    congr 1
    exact μ.E_congr fun a => ih fun l => New (a :: l)

/-- Exchange lemma, given that H goes through s: H and the draws have one law μ. If every tape has at
most c new draws, a program that reads draw j only if H is new there reads at most c draws in the mean. -/
theorem exchange (New : List Ω → Ω → Prop) (c n : ℕ)
    (hc : ∀ l : List Ω, #{j ∈ range l.length | NewAt New l j} ≤ c)
    (read : Ω → List Ω → Finset ℕ) (hr : ∀ H l, ∀ j ∈ read H l, j < l.length ∧ New (l.take j) H) :
    μ.E (fun H => μ.Ex n fun l => #(read H l)) ≤ c := by
  refine (μ.E_mono fun H => μ.Ex_mono n (g := fun l => ∑ j ∈ range n, ind (New (l.take j) H)) fun l hl => ?_).trans ?_
  · rw [sum_ind]
    exact_mod_cast card_le_card fun j hj => mem_filter.mpr ⟨mem_range.mpr (hl ▸ (hr H l j hj).1), (hr H l j hj).2⟩
  · rw [exchange_eq, ← μ.Ex_const n (c : ℝ)]
    refine μ.Ex_mono n fun l hl => ?_
    have := hc l
    rw [hl] at this
    exact (sum_ind (range n) (NewAt New l)).trans_le (Nat.cast_le.mpr this)

/-- A draw H, then the extractor's reading for H on an independent tape: at most Kℓ draws in the mean. -/
theorem cover_cost (ℓ : ℕ) (hpos : ∀ a, pos a ⊆ range ℓ) (hne : ∀ a u, val a = some u → (pos a).Nonempty) (n : ℕ) :
    μ.E (fun H => μ.Ex n fun l => (((val H).elim 0 fun u => eReads val K pos u (pos H) l : ℕ) : ℝ)) ≤ K * ℓ := by
  have := exchange μ (New val K pos) (K * ℓ) n (new_count val K pos ℓ hpos)
    (fun H l => range ((val H).elim 0 fun u => eReads val K pos u (pos H) l)) (by
      intro H l j hj
      cases hv : val H with
      | none => simp [hv] at hj
      | some u => exact new_of_lt_eReads val K pos u H hv (hne H u hv) l j (by simpa [hv] using hj))
  simpa only [card_range, Nat.cast_mul] using this

/-- A draw H, then the filter for its value: at most K draws in the mean. -/
theorem filter_cost (n : ℕ) :
    μ.E (fun H => μ.Ex n fun l => (((val H).elim 0 fun u => fReads val K u ∅ l : ℕ) : ℝ)) ≤ K := by
  have := exchange μ (New val K fun _ => {0}) (K * 1) n (new_count val K (fun _ => {0}) 1 (by simp))
    (fun H l => range ((val H).elim 0 fun u => fReads val K u ∅ l)) (by
      intro H l j hj
      cases hv : val H with
      | none => simp [hv] at hj
      | some u => exact new_of_lt_fReads val K (fun _ => {0}) u H hv (by simp) l j (by simpa [hv] using hj))
  simpa only [card_range, mul_one] using this

/-- Chain step: in a growing sequence of events, the union of those of probability ≤ ε has probability ≤ ε. -/
theorem chain (A : ℕ → Ω → Prop) (mono : ∀ i j, i ≤ j → ∀ a, A i a → A j a) (ε : ℝ) (h0 : 0 ≤ ε) :
    μ.P (fun a => ∃ j, μ.P (A j) ≤ ε ∧ A j a) ≤ ε := by
  by_cases hne : ∃ a j, μ.P (A j) ≤ ε ∧ A j a
  · have : ∀ a, ∃ j, (∃ i, μ.P (A i) ≤ ε ∧ A i a) → μ.P (A j) ≤ ε ∧ A j a := fun a => by
      by_cases h : ∃ i, μ.P (A i) ≤ ε ∧ A i a
      · obtain ⟨i, hi⟩ := h; exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose j hj using this
    obtain ⟨a0, ha0⟩ := hne
    obtain ⟨b, hb, hmax⟩ := exists_max_image (univ.filter fun a => ∃ i, μ.P (A i) ≤ ε ∧ A i a) j ⟨a0, by simpa using ha0⟩
    refine (μ.P_mono fun a ha => ?_).trans (hj b (by simpa using hb)).1
    exact mono _ _ (hmax a (by simpa using ha)) a (hj a ha).2
  · refine (μ.P_mono fun a ha => hne ⟨a, ha⟩).trans ?_
    rw [Law.P_false]; exact h0
end mean
end TapeTheorems
