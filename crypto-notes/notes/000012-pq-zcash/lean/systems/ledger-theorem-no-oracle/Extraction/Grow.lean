import Extraction.Filter
/-! Forking at the last challenge: growth draws on one tape. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
section
variable {Ω V : Type} (val : Ω → Option V) (K : ℕ) (pos : Ω → Finset ℕ) (u : V)
/-- Growth draws: a draw of value u that opens a position outside A, with its first such position. -/
noncomputable def grow : Finset ℕ → List Ω → List (Ω × ℕ)
  | _, [] => []
  | A, b :: l => if val b = some u ∧ ¬ pos b ⊆ A then
      (b, sInf {p | p ∈ pos b ∧ p ∉ A}) :: grow (insert (sInf {p | p ∈ pos b ∧ p ∉ A}) A) l else grow A l
/-- The positions that have joined. -/
def posns (g : List (Ω × ℕ)) : Finset ℕ := (g.map (·.2)).toFinset
/-- Draws read: the filter, then on until a growth draws are found or W lies in their positions. -/
noncomputable def gReads (a : ℕ) (W : Finset ℕ) (l : List Ω) : ℕ :=
  if filt val K u ∅ l = .pass then sInf {j | fReads val K u ∅ l ≤ j ∧
    (a ≤ (grow val pos u ∅ (l.take j)).length ∨ W ⊆ posns (grow val pos u ∅ (l.take j)) ∨ j = l.length)}
  else fReads val K u ∅ l
/-- The growth draws that are held. -/
noncomputable def held (a : ℕ) (W : Finset ℕ) (l : List Ω) : List (Ω × ℕ) :=
  (grow val pos u ∅ (l.take (gReads val K pos u a W l))).take a

theorem posns_cons (A : Finset ℕ) (e : Ω × ℕ) (g) : A ∪ posns (e :: g) = insert e.2 A ∪ posns g := by
  simp [posns]
theorem posns_mono {g g' : List (Ω × ℕ)} (h : g <+: g') : posns g ⊆ posns g' :=
  fun _ hp => List.mem_toFinset.mpr (List.map_subset _ h.subset (List.mem_toFinset.mp hp))
theorem grow_spec (l : List Ω) : ∀ A, (∀ e ∈ grow val pos u A l, val e.1 = some u ∧ e.2 ∈ pos e.1 ∧ e.2 ∉ A) ∧
    ((grow val pos u A l).map (·.2)).Nodup ∧ (grow val pos u A l).length ≤ l.length := by
  induction l with
  | nil => intro A; simp [grow]
  | cons b l ih =>
    intro A; simp only [grow]; split_ifs with c
    · obtain ⟨h1, h2, h3⟩ := ih (insert (sInf {p | p ∈ pos b ∧ p ∉ A}) A)
      refine ⟨List.forall_mem_cons.mpr ⟨⟨c.1, Nat.sInf_mem (s := {p | p ∈ pos b ∧ p ∉ A}) (not_subset.mp c.2)⟩,
        fun e he => ⟨(h1 e he).1, (h1 e he).2.1, fun h => (h1 e he).2.2 (mem_insert_of_mem h)⟩⟩,
        List.nodup_cons.mpr ⟨fun h => ?_, h2⟩, Nat.succ_le_succ h3⟩
      obtain ⟨e, he, ee⟩ := List.mem_map.mp h
      exact (h1 e he).2.2 (mem_insert.mpr (Or.inl ee))
    · exact ⟨(ih A).1, (ih A).2.1, (ih A).2.2.trans (Nat.le_succ _)⟩
theorem grow_append (l' l : List Ω) : ∀ A, grow val pos u A (l ++ l') =
    grow val pos u A l ++ grow val pos u (A ∪ posns (grow val pos u A l)) l' := by
  induction l with
  | nil => intro A; simp [grow, posns]
  | cons b l ih => intro A; simp only [List.cons_append, grow]; split_ifs <;> simp only [ih, posns_cons, List.cons_append]
theorem grow_prefix {l l' : List Ω} (h : l <+: l') (A) : grow val pos u A l <+: grow val pos u A l' := by
  obtain ⟨x, rfl⟩ := h; exact ⟨_, (grow_append val pos u x l A).symm⟩
theorem grow_none (l : List Ω) (h : ∀ b ∈ l, val b ≠ some u) (A) : grow val pos u A l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [grow, h b List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
omit u in
def NewG (a : ℕ) (pre : List Ω) (b : Ω) : Prop := ∃ u, val b = some u ∧
  (u ∈ lst val K ∅ pre ∨ (lst val K ∅ pre).card < K) ∧ (grow val pos u ∅ pre).length < a ∧ ¬ pos b ⊆ posns (grow val pos u ∅ pre)
theorem lt_gReads {a : ℕ} (a0 : 0 < a) {W : Finset ℕ} (hne : W.Nonempty) (l : List Ω) (j : ℕ) (h : j < gReads val K pos u a W l) :
    j < l.length ∧ (u ∈ lst val K ∅ (l.take j) ∨ (lst val K ∅ (l.take j)).card < K) ∧
      (grow val pos u ∅ (l.take j)).length < a ∧ ¬ W ⊆ posns (grow val pos u ∅ (l.take j)) := by
  by_cases hf : j < fReads val K u ∅ l
  · obtain ⟨h1, h2⟩ := lt_fReads val K u l ∅ j hf
    rw [grow_none val pos u _ h2]
    exact ⟨hf.trans_le (fReads_le val K u l ∅), Or.inr h1, a0, by simpa [posns] using hne.ne_empty⟩
  · unfold gReads at h; split_ifs at h with hp
    · have h1 := Nat.notMem_of_lt_sInf h
      simp only [Set.mem_setOf_eq, not_and, not_or, not_le] at h1
      refine ⟨h.trans_le (Nat.sInf_le (And.intro (fReads_le val K u l ∅) (Or.inr (Or.inr rfl)))),
        Or.inl (pass_take val K u l ∅ j hp (by omega)), (h1 (by omega)).1, (h1 (by omega)).2.1⟩
    · exact absurd h hf
/-- If W is not inside the first a - 1 positions and the reading stopped, a draws are held. -/
theorem held_length {a : ℕ} {W : Finset ℕ} {l : List Ω} (hp : filt val K u ∅ l = .pass)
    (hs : gReads val K pos u a W l ≠ l.length) (hW : ¬ W ⊆ posns ((grow val pos u ∅ l).take (a - 1))) :
    (held val K pos u a W l).length = a := by
  have := (Nat.sInf_mem (s := {j | fReads val K u ∅ l ≤ j ∧ (a ≤ (grow val pos u ∅ (l.take j)).length ∨
    W ⊆ posns (grow val pos u ∅ (l.take j)) ∨ j = l.length)}) ⟨_, fReads_le val K u l ∅, Or.inr (Or.inr rfl)⟩).2
  simp only [held, gReads, if_pos hp] at hs ⊢
  refine List.length_take_of_le (not_lt.mp fun lt => hW (((this.resolve_left (not_le.mpr lt)).resolve_right hs).trans
    (posns_mono (List.prefix_take_iff.mpr ⟨grow_prefix val pos u (List.take_prefix _ _) _, by omega⟩))))
theorem held_get {a : ℕ} (a0 : 0 < a) {W : Finset ℕ} (hne : W.Nonempty) {l : List Ω} {m e}
    (h : (held val K pos u a W l)[m]? = some e) :
    (grow val pos u ∅ l)[m]? = some e ∧ ¬ W ⊆ posns ((grow val pos u ∅ l).take m) := by
  have key := lt_gReads val K pos u a0 hne l
  unfold held at h
  generalize gReads val K pos u a W l = j at h key
  have pre := fun j => grow_prefix val pos u (List.take_prefix j l) ∅
  have lt := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨x, hx⟩ := (List.take_prefix a _).trans (pre j)
  refine ⟨by rw [← hx, List.getElem?_append_left lt, h], fun hs => ?_⟩
  cases j with
  | zero => simp [grow] at lt
  | succ j =>
    refine (key j j.lt_succ_self).2.2.2 (hs.trans (posns_mono
      (List.prefix_of_prefix_length_le (List.take_prefix _ _) (pre j) ?_)))
    have := (grow_spec val pos u l[j]?.toList (∅ ∪ posns (grow val pos u ∅ (l.take j)))).2.2.trans Option.length_toList_le
    rw [List.take_add_one, grow_append, List.length_take, List.length_append] at lt
    rw [List.length_take]; omega
omit u in
theorem newG_count (a : ℕ) (l : List Ω) : #{j ∈ range l.length | NewAt (NewG val K pos a) l j} ≤ K * a := by
  let x : ℕ → Option V × ℕ := fun j => (l[j]?.bind val, (l[j]?.bind val).elim 0 fun u => (grow val pos u ∅ (l.take j)).length)
  have key : ∀ i j, i < j → NewAt (NewG val K pos a) l i → x i ≠ x j := by
    rintro i j hij ⟨b, hb, u, hv, -, -, h⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1, hb, Option.bind_some, hv] at e2
    have := (grow_prefix val pos u (List.take_prefix_take_left (l := l) (Nat.succ_le_of_lt hij)) ∅).length_le
    rw [List.take_add_one, grow_append, hb] at this
    simp [grow, hv, h] at this e2; omega
  refine (card_le_card_of_injOn (t := ((lst val K ∅ l).image some) ×ˢ range a) x ?_ ?_).trans ?_
  · intro j hj
    obtain ⟨b, hb, u, hv, h1, h2, -⟩ := (mem_filter.mp hj).2
    refine mem_product.mpr ⟨mem_image.mpr ⟨u, ?_, by simp [x, hb, hv]⟩, by simpa [x, hb, hv] using h2⟩
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    rw [← List.take_append_drop j l, lst_append, List.drop_eq_getElem_cons hj]
    rcases h1 with h1 | h1
    · exact sub_lst val K _ _ h1
    · simp only [lst, not_le.mpr h1, if_false]; exact sub_lst val K _ _ (by simp [hv])
  · intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (key i j h (mem_filter.mp hi).2), h, absurd e.symm (key j i h (mem_filter.mp hj).2)]
  · rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (lst_card val K l))
end

variable {Ω V : Type} [Fintype Ω] (μ : Law Ω) (val : Ω → Option V) (K : ℕ) (pos : Ω → Finset ℕ)
theorem grow_cost {a : ℕ} (a0 : 0 < a) (hne : ∀ b u, val b = some u → (pos b).Nonempty) (n : ℕ) :
    μ.E (fun H => μ.Ex n fun l => (((val H).elim 0 fun u => gReads val K pos u a (pos H) l : ℕ) : ℝ)) ≤ K * a := by
  have := exchange μ (NewG val K pos a) (K * a) n (newG_count val K pos a)
    (fun H l => range ((val H).elim 0 fun u => gReads val K pos u a (pos H) l)) (by
      intro H l j hj
      cases hv : val H with
      | none => simp [hv] at hj
      | some u => exact (lt_gReads val K pos u a0 (hne H u hv) l j (by simpa [hv] using hj)).imp id fun h => ⟨u, hv, h⟩)
  simpa only [card_range, Nat.cast_mul] using this
theorem dominate' (u : V) (g : Ω → ℝ) (g0 : ∀ b, 0 ≤ g b) (n : ℕ) : ∀ A m, μ.Ex n (fun l =>
    μ.P (fun H => val H = some u ∧ ¬ pos H ⊆ A ∪ posns ((grow val pos u A l).take m)) *
      (grow val pos u A l)[m]?.elim 0 fun e => g e.1) ≤ μ.E fun b => ind (val b = some u) * g b := by
  have c0 : 0 ≤ μ.E fun b => ind (val b = some u) * g b := μ.E_nonneg fun b => mul_nonneg (ind_nonneg _) (g0 b)
  induction n with
  | zero => intro A m; simpa [Law.Ex_zero, grow] using c0
  | succ n ih =>
    intro A m
    rw [Law.Ex_succ]
    cases m with
    | succ m =>
      refine μ.E_le fun b => ?_
      by_cases c : val b = some u ∧ ¬ pos b ⊆ A
      · simp only [grow, if_pos c, List.take_succ_cons, posns_cons, List.getElem?_cons_succ]; exact ih _ m
      · simp only [grow, if_neg c]; exact ih A _
    | zero =>
      have := ih A 0
      simp only [List.take_zero, posns, List.map_nil, List.toFinset_nil, union_empty] at this ⊢
      set q := μ.P fun H => val H = some u ∧ ¬ pos H ⊆ A with hq
      refine (μ.E_mono (g := fun b => q * (ind (val b = some u) * g b) + (1 - ind (val b = some u ∧ ¬ pos b ⊆ A)) *
        μ.E fun b => ind (val b = some u) * g b) fun b => ?_).trans (le_of_eq ?_)
      · by_cases c : val b = some u ∧ ¬ pos b ⊆ A
        · simp [grow, if_pos c, ind_pos c, ind_pos c.1, Law.Ex_const]
        · simp only [grow, if_neg c, ind_neg c]
          nlinarith [mul_nonneg (μ.P_nonneg fun H => val H = some u ∧ ¬ pos H ⊆ A) (mul_nonneg (ind_nonneg (val b = some u)) (g0 b))]
      · rw [Law.E_add, Law.E_mul, Law.E_mul', Law.E_sub, Law.E_const]
        change q * _ + (1 - q) * _ = _; ring
/-- Held draw m is no likelier to be a given run than the main run is. -/
theorem dominate {a : ℕ} (a0 : 0 < a) (hne : ∀ b u, val b = some u → (pos b).Nonempty) (g : Ω → ℝ) (g0 : ∀ b, 0 ≤ g b)
    (n m : ℕ) : μ.E (fun H => μ.Ex n fun l => (val H).elim 0 fun u =>
      (held val K pos u a (pos H) l)[m]?.elim 0 fun e => g e.1) ≤ μ.E g := by
  let U := univ.biUnion fun b => (val b).toFinset
  refine le_trans ?_ ((sum_le_sum (s := U) fun u _ => dominate' μ val pos u g g0 n ∅ m).trans ?_)
  · rw [← Law.Ex_sum]
    refine (Law.E_comm _ _ _).trans_le (Law.E_mono _ fun v => ?_)
    simp only [Law.P, ← Law.E_mul', ← Law.E_sum]
    refine μ.E_mono fun H => ?_
    have nn : ∀ u ∈ U, 0 ≤ ind (val H = some u ∧ ¬ pos H ⊆ ∅ ∪ posns ((grow val pos u ∅ (List.ofFn v)).take m)) *
        (grow val pos u ∅ (List.ofFn v))[m]?.elim 0 fun e => g e.1 := fun u _ => mul_nonneg (ind_nonneg _) (by
      cases (grow val pos u ∅ (List.ofFn v))[m]?; exacts [le_rfl, g0 _])
    cases hv : val H with
    | none => rw [hv] at nn; exact sum_nonneg nn
    | some u =>
      rw [hv] at nn
      cases hh : (held val K pos u a (pos H) (List.ofFn v))[m]? with
      | none => simp only [Option.elim_some, hh]; exact sum_nonneg nn
      | some e =>
        obtain ⟨h1, h2⟩ := held_get val K pos u a0 (hne H u hv) hh
        refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_biUnion.mpr ⟨H, mem_univ _, by simp [hv]⟩ : u ∈ U))
        simp [hh, h1, h2, ind]
  · rw [← Law.E_sum]
    refine μ.E_mono fun b => ?_
    rw [← sum_mul, sum_ind]
    exact mul_le_of_le_one_left (g0 b) (Nat.cast_le_one.mpr (card_le_one.mpr fun x hx y hy =>
      Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)))
end TapeTheorems
