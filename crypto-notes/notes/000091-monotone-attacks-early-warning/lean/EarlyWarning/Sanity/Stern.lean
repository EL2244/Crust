import EarlyWarning.Sanity.Decoders

/-! # Stern's iteration merges two lists -/

noncomputable section
namespace EarlyWarning
open Matrix

/-- A vector with at most `p` nonzero entries is a sum of `p` errors. -/
theorem exists_errorVector_eq {p : ℕ} {u : ErrorVector} (h : hammingNorm u ≤ p) : ∃ x : Fin p → Error, errorVector (List.ofFn x) = u := by
  induction p generalizing u with
  | zero => exact ⟨nofun, (hammingNorm_eq_zero.1 (Nat.le_zero.1 h)).symm⟩
  | succ p ih =>
    obtain ⟨i, hi⟩ : ∃ i, hammingNorm (Function.update u i 0) ≤ p := by
      by_cases zero : u = 0
      · exact ⟨.inl 0, by simp [zero]⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.1 zero
      refine ⟨i, Nat.le_of_lt_succ (lt_of_lt_of_le ?_ h)⟩
      rw [← card_supp, ← card_supp]
      refine Finset.card_lt_card ⟨fun j hj => mem_supp.2 fun h => mem_supp.1 hj ?_, fun h => ?_⟩
      · rw [Function.update_apply, h, ite_self]
      · simpa using h (mem_supp.2 hi)
    obtain ⟨x, hx⟩ := ih hi
    refine ⟨Fin.cons (i, u i) x, funext fun j => ?_⟩
    rw [List.ofFn_succ, errorVector_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, hx, Pi.add_apply]
    by_cases hj : j = i <;> simp [hj]

/-- A base list, with an empty block appended to each vector. -/
def Split.list (s : Split) (p : ℕ) (left : Bool) : List (Position ⊕ Fin 0 → 𝔽) :=
  (Set.toFinite (s.base p left)).toFinset.toList.map (Sum.elim · 0)

theorem Split.length_list (s : Split) (p : ℕ) (left : Bool) : (s.list p left).length ≤ 2 ^ (32 * p) := by
  classical
  rw [Split.list, List.length_map, Finset.length_toList]
  calc _ ≤ (Finset.univ.image fun x : Fin p → Error => errorVector (List.ofFn x)).card :=
        Finset.card_le_card fun u hu => by simpa using exists_errorVector_eq ((Set.Finite.mem_toFinset _).1 hu).1
    _ ≤ Fintype.card (Fin p → Error) := Finset.card_image_le
    _ ≤ _ := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, card_position, card_field, q_eq, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) p

theorem length_one_pair {V : Type} [Add V] [DecidableEq V] {L R : List V} (hL : L.Nodup) (hR : R.Nodup) (c : V × V) :
    (L.flatMap fun a => (R.filter fun b => (a, b) = c).map (a + ·)).length ≤ 1 := by
  have each (a) : ((R.filter fun b => (a, b) = c).map (a + ·)).length ≤ if a == c.1 then 1 else 0 := by
    rw [List.length_map, ← List.countP_eq_length_filter]
    split_ifs with h
    · exact le_trans (List.countP_mono_left fun b _ hb => by simp [← of_decide_eq_true hb]) (List.nodup_iff_count_le_one.1 hR c.2)
    · exact (List.countP_eq_zero.2 fun b _ hb => h (by simp [← of_decide_eq_true hb])).le
  rw [List.length_flatMap]
  refine (List.sum_le_sum fun a _ => each a).trans ?_
  exact le_trans (by simp [List.count_eq_countP, List.countP_eq_length_filter, List.sum_map_ite, beq_eq_decide]) (List.nodup_iff_count_le_one.1 hL c.1)

open Classical in
/-- Two leaves, and a root that keeps one sum that is wanted, if there is one. -/
def oneSum {V : Type} [Add V] [Nonempty V] (left right : List V) (wanted : V → Prop) : MergeTree V :=
  .node (.leaf left) (.leaf right) 0 fun L R a b => (a, b) = epsilon fun c : V × V => c.1 ∈ L ∧ c.2 ∈ R ∧ wanted (c.1 + c.2)

section
variable {V : Type} [Add V] [Nonempty V] {left right : List V} {wanted : V → Prop} {extend : Syndrome → V → V} {y : Syndrome}

theorem exists_mem_oneSum {a b : V} (ha : a ∈ left) (hb : b ∈ right) (h : wanted (extend (y - 0) a + extend 0 b)) :
    ∃ a b, extend (y - 0) a + extend 0 b ∈ (oneSum left right wanted).list extend y ∧ wanted (extend (y - 0) a + extend 0 b) := by
  have good := Classical.epsilon_spec (p := fun c : V × V => c.1 ∈ left.map (extend (y - 0)) ∧ c.2 ∈ right.map (extend 0) ∧
    wanted (c.1 + c.2)) ⟨(_, _), List.mem_map_of_mem ha, List.mem_map_of_mem hb, h⟩
  obtain ⟨a, -, ha⟩ := List.mem_map.1 good.1
  obtain ⟨b, -, hb⟩ := List.mem_map.1 good.2.1
  refine ⟨a, b, ?_, ?_⟩ <;> rw [ha, hb]
  · exact List.mem_flatMap.2 ⟨_, good.1, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨good.2.1, by simp [MergeTree.list]⟩, rfl⟩⟩
  · exact good.2.2

theorem totalLength_oneSum (hL : (left.map (extend (y - 0))).Nodup) (hR : (right.map (extend 0)).Nodup) :
    (oneSum left right wanted).totalLength extend y ≤ 1 + left.length + right.length := by
  classical
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have := length_one_pair hL hR (Classical.epsilon fun c : V × V =>
    c.1 ∈ left.map (extend (y - 0)) ∧ c.2 ∈ right.map (extend 0) ∧ wanted (c.1 + c.2))
  simp only [oneSum, MergeTree.list]
  convert this
  rfl

end

/-- Stern's iteration as a tree. The root has to keep only the sum that is accepted. -/
@[reducible] def sternChoices (p : ℕ) {H : ParityCheck} {s : Split} (independent : IsUnit (H.submatrix id s.chosen)) : MergeChoices H where
  extra := 0
  appended := 0
  chosen := s.chosen.trans .inl
  independent := independent
  tree := oneSum (s.list p true) (s.list p false) fun w => stern p (H, H *ᵥ (w ∘ .inl), s) = some (w ∘ .inl)
  two_leaves := le_rfl

theorem MergeChoices.mulVec_extend {H : ParityCheck} (m : MergeChoices H) (y : Syndrome) (u) :
    fromCols H m.appended *ᵥ m.extend y u = y := by
  rw [extend, mulVec_add, mulVec_solveOn m.independent, add_sub_cancel]

theorem MergeChoices.extend_apply {H : ParityCheck} (m : MergeChoices H) (y : Syndrome) (u) {i} (hi : i ∉ Set.range m.chosen) :
    m.extend y u i = u i := by
  rw [extend, Pi.add_apply, solveOn_eq_zero _ _ hi, add_zero]

section
variable {p : ℕ} {H : ParityCheck} {s : Split} (independent : IsUnit (H.submatrix id s.chosen))

theorem sternChoices_extend_apply (y : Syndrome) (u) {i} (hi : i ∉ Set.range s.chosen) :
    (sternChoices p independent).extend y u (.inl i) = u (.inl i) :=
  MergeChoices.extend_apply _ _ _ fun ⟨r, hr⟩ => hi ⟨r, Sum.inl.inj hr⟩

theorem sternChoices_syndrome (y : Syndrome) (a b) :
    H *ᵥ (((sternChoices p independent).extend (y - 0) a + (sternChoices p independent).extend 0 b) ∘ .inl) = y := by
  have syndrome (w : Position ⊕ Fin 0 → 𝔽) : H *ᵥ (w ∘ .inl) = fromCols H (sternChoices p independent).appended *ᵥ w := by
    rw [fromCols_mulVec, zero_mulVec, add_zero]
  rw [syndrome, mulVec_add, MergeChoices.mulVec_extend, MergeChoices.mulVec_extend, sub_add_cancel]

theorem nodup_extend (left : Bool) (y : Syndrome) : ((s.list p left).map ((sternChoices p independent).extend y)).Nodup := by
  rw [Split.list, List.map_map]
  refine (Finset.nodup_toList _).map_on fun a ha b hb h => funext fun i => ?_
  rw [Finset.mem_toList, Set.Finite.mem_toFinset] at ha hb
  by_cases hi : i ∈ s.part left
  · have := congrFun h (.inl i)
    rwa [Function.comp_apply, Function.comp_apply, sternChoices_extend_apply _ _ _ hi.1, sternChoices_extend_apply _ _ _ hi.1] at this
  · rw [ha.2 i hi, hb.2 i hi]

theorem totalLength_sternChoices (y : Syndrome) :
    (sternChoices p independent).tree.totalLength (sternChoices p independent).extend y ≤ 2 ^ (32 * p + 2) := by
  have total := totalLength_oneSum (wanted := fun w => stern p (H, H *ᵥ (w ∘ .inl), s) = some (w ∘ .inl))
    (nodup_extend (p := p) independent true (y - 0)) (nodup_extend independent false 0)
  refine total.trans ((add_le_add (add_le_add (Nat.one_le_two_pow (n := 32 * p)) (s.length_list p true)) (s.length_list p false)).trans ?_)
  rw [pow_add]
  generalize 2 ^ (32 * p) = n
  omega

end

theorem stern_isMergeTreeDecoder (coins) (p : ℕ) : IsMergeTreeDecoder coins (stern p) 1 (2 ^ (32 * p + 2)) := fun X v _ => by
  classical
  generalize parityCheck X = H
  refine ⟨fun s => if h : IsUnit (H.submatrix id s.chosen) then [sternChoices p h] else [], fun s e found => ?_,
    fun s m hm => ?_, Law.ex_le_const _ fun s => Law.ex_le_const _ fun e => ?_⟩
  · obtain ⟨accepted, he⟩ := Option.dite_none_right_eq_some.1 found
    obtain ⟨a, ha, b, hb, sum, -⟩ := accepted.2.choose_spec
    rw [Option.some.inj he] at sum
    refine ⟨sternChoices p accepted.1, by simp only [dite_eq_left accepted.1, List.mem_singleton], ?_⟩
    have mem {u left} (hu : u ∈ s.base p left) : Sum.elim u 0 ∈ s.list p left :=
      List.mem_map_of_mem (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 hu))
    obtain ⟨a', b', kept, wanted⟩ := exists_mem_oneSum (y := H *ᵥ e) (extend := (sternChoices p accepted.1).extend)
      (wanted := fun w => stern p (H, H *ᵥ (w ∘ .inl), s) = some (w ∘ .inl)) (mem ha) (mem hb) (by
        have hs := sternChoices_syndrome (p := p) accepted.1 (H *ᵥ e) (Sum.elim a 0) (Sum.elim b 0)
        rw [hs, found, Option.some_inj]
        refine sum.trans (((eq_add_solveOn (u := a + b) accepted.1 fun i hi => ?_).trans (by rw [hs])).symm)
        rw [Function.comp_apply, Pi.add_apply, sternChoices_extend_apply _ _ _ hi, sternChoices_extend_apply _ _ _ hi]
        rfl)
    rw [sternChoices_syndrome, found, Option.some_inj] at wanted
    have restrict (w : Position ⊕ Fin 0 → 𝔽) : Sum.elim (w ∘ .inl) 0 = w := funext fun | .inl _ => rfl | .inr i => i.elim0
    exact (wanted ▸ restrict _ : Sum.elim e 0 = _) ▸ kept
  · dsimp only at hm
    split_ifs at hm
    exacts [List.mem_singleton.1 hm ▸ le_rfl, (List.not_mem_nil hm).elim]
  · dsimp only
    split_ifs with h
    · rw [List.map_singleton, List.sum_singleton]
      exact_mod_cast totalLength_sternChoices h _
    · positivity

theorem stern_merges_lists : SternMergesLists := fun coins =>
  ⟨stern_isMergeTreeDecoder coins, (warns_at_178 _ coins).1.2 _
    ((merge_trees_are_within_baseline _ coins _ 40.5).1 ((stern_isMergeTreeDecoder coins 1).mono (by decide) (by numerical))).2⟩

end EarlyWarning
