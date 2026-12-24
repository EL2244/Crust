import MappingClasses.Words.Transducers

/-!
# Operations on compressed words

Words can be measured, reversed, raised to powers, cut, searched and compared in polynomial time. This includes the two
operations that Section 6.4 quotes from Lohrey: taking subwords, and finding longest common prefixes. Substitutions are
transducers with one state, and the searches are binary searches on the length of a prefix.
-/

noncomputable section

namespace MappingClasses

open Complexity

open StraightLine

variable {α : Type*} {e : α → Tree} {β γ : Type}

theorem le_commonPrefixLength_iff {u v : List β} {k : ℕ} :
    k ≤ commonPrefixLength u v ↔ k ≤ u.length ∧ k ≤ v.length ∧ u.take k = v.take k := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih => cases u <;> cases v <;> simp [commonPrefixLength]; split_ifs <;> grind

/-- After their longest common prefix, two lists begin with different letters. -/
theorem exists_commonPrefix (u v : List β) : ∃ p u' v', u = p ++ u' ∧ v = p ++ v' ∧
    commonPrefixLength u v = p.length ∧ ∀ x ∈ u'.head?, x ∉ v'.head? := by
  induction u generalizing v with
  | nil => exact ⟨[], [], v, by simp [commonPrefixLength]⟩
  | cons x u ih =>
    obtain _ | ⟨y, v⟩ := v
    · exact ⟨[], x :: u, [], by simp [commonPrefixLength]⟩
    obtain rfl | ne := eq_or_ne x y
    · obtain ⟨p, u', v', rfl, rfl, eq, differ⟩ := ih v
      exact ⟨x :: p, u', v', rfl, rfl, by simp [commonPrefixLength, eq], differ⟩
    · exact ⟨[], x :: u, y :: v, by simp [commonPrefixLength, ne, ne.symm]⟩

namespace Word

variable [Coded β] [Coded γ] {u v w : α → Word β} {k : α → ℕ} {p : α → β → Bool}

@[ptime] theorem btime_length (hw : PTime e w) : BTime e fun a => (w a).length :=
  (btime_length_word (ptime_program hw)).congr (by simp)

@[ptime] theorem ptime_head? (hw : PTime e w) : PTime e fun a => (w a).head? := by
  have : PTime e fun a => sorted (w a).letters := ptime_letters hw
  refine ptime_recursion (fun _ u => u.head?) (fun _ x _ => x.2) (fun _ u _ _ _ _ => by cases u <;> simp_all)
    (.mem (l := fun a => none :: (sorted (w a).letters).map some) (by polytime)) (fun a u h => ?_) hw (.const none)
    PTime.var.some (by polytime)
  cases u; exacts [.head _, by simpa using h.subset List.mem_cons_self]

@[ptime] theorem ptime_reverse (hw : PTime e w) : PTime e fun a => (w a).reverse :=
  ptime_recursion (fun _ u => mk u.reverse) (fun _ x y => y.2 ++ x.2) (fun _ _ _ _ _ _ => Word.ext List.reverse_append)
    (smallIf_cheap (ptime_cost hw).pbound) (fun a _ h => (w a).cheap.reverse.factors le_rfl (by simpa using h)) hw
    (.const (mk [])) (ptime_mk (.cons .var .nil)) (by polytime)

/-- A power is found by repeated squaring. -/
@[ptime] theorem ptime_pow (hw : PTime e w) (hk : BTime e k) : PTime e fun a => (w a).pow (k a) := by
  obtain ⟨H, hH, lt⟩ := hk.exists_length
  obtain ⟨b, hb, short⟩ := smallIf_cheap (β := β) ((ptime_cost hw).addNat hH).pbound
  have cheap (a d) : Cheap ((w a).cost + H a) {((w a).pow (k a / d)).toList} :=
    ((w a).cheap.pow rfl ((Nat.div_le_self ..).trans (lt a).le)).mono le_rfl fun _ => .inl
  refine (PTime.recurrence_of_small (σ := fun a i => (w a).pow (k a / 2 ^ (H a - i)))
    (f := fun a i x => x ++ x ++ if (k a).testBit (H a - (i + 1)) then w a else ⟨[]⟩) (fun a i hi => Word.ext ?_) hH
    ((PTime.const (mk [])).congr fun a => by simp [pow, Nat.div_eq_of_lt (lt a)]) (by polytime) hb
    fun a i _ => short a _ (cheap a _)).congr (by simp)
  rw [show H a - i = H a - (i + 1) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.testBit_eq_decide_div_mod_eq]
  generalize k a / 2 ^ (H a - (i + 1)) = n
  conv_lhs => rw [show n = n / 2 + n / 2 + n % 2 by omega]
  simp only [toList_pow, toList_append, ← List.replicate_append_replicate, List.flatten_append]
  obtain h | h := Nat.mod_two_eq_zero_or_one n <;> simp [h]

/-- A prefix is found by going down to ever shorter parts around the cut, and collecting those that lie before it. -/
@[ptime] theorem ptime_take (hw : PTime e w) (hk : BTime e k) : PTime e fun a => (w a).take (k a) := by
  let splits (a : α) (x : Word β) : List (Word β × Word β) :=
    ((w a).parts.flatMap fun u => (w a).parts.map (u, ·)).filter fun p => p.1 ≠ ⟨[]⟩ ∧ p.2 ≠ ⟨[]⟩ ∧ x = p.1 ++ p.2
  -- The state consists of the prefix that has been collected so far, and the part in which the cut lies.
  let step (a : α) (s : Word β × Word β) : Word β × Word β :=
    (splits a s.2).head?.elim s fun p => if k a < (s.1 ++ p.1).length then (s.1, p.1) else (s.1 ++ p.1, p.2)
  have mem_splits (a x u v) : (u, v) ∈ splits a x ↔
      (u ∈ (w a).parts ∧ v ∈ (w a).parts) ∧ u.toList ≠ [] ∧ v.toList ≠ [] ∧ x = u ++ v := by
    cases u; cases v; simp [splits]
  -- That part gets shorter in each step, so after more steps than there are parts it has at most one letter.
  have inv (a i s) (eq : (step a)^[i] (⟨[]⟩, w a) = s) : s.2 ∈ (w a).parts ∧ s.1.length ≤ k a ∧
      (w a).toList.take (k a) = s.1.toList ++ s.2.toList.take (k a - s.1.length) ∧
      (2 ≤ s.2.length → (w a).parts.countP (·.length < s.2.length) + i ≤ (w a).parts.length) := by
    induction i generalizing s with
    | zero => exact eq ▸ ⟨mem_parts_self _, Nat.zero_le _, rfl, fun _ => List.countP_le_length⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply'] at eq
      generalize (step a)^[i] (⟨[]⟩, w a) = t at ih eq
      obtain ⟨mem, le, take, rank⟩ := ih t rfl
      simp only [step] at eq
      rcases h : (splits a t.2).head? with _ | ⟨u, v⟩ <;> rw [h] at eq
      · refine eq ▸ ⟨mem, le, take, fun long => ?_⟩
        obtain ⟨u, hu, v, hv, split⟩ := exists_append_of_mem_parts mem long
        simpa [List.head?_eq_none_iff.1 h] using (mem_splits ..).2 ⟨⟨hu, hv⟩, split⟩
      obtain ⟨⟨hu, hv⟩, left, right, split⟩ := (mem_splits ..).1 (List.mem_of_head? h)
      rw [← List.length_pos_iff] at left right
      have sum : t.2.toList.length = u.toList.length + v.toList.length := by simp [split]
      have lower (y) (hy : y ∈ (w a).parts) (lt : y.toList.length < t.2.toList.length) :=
        (Nat.add_lt_add_right (countP_rank_lt length hy lt) i).trans_le (rank (by simp only [length]; omega))
      rw [Option.elim_some] at eq
      split_ifs at eq with lt <;> subst eq <;> simp only [length, toList_append, List.length_append] at le lt take ⊢
      · exact ⟨hu, le, by rw [take, split, toList_append, List.take_append_of_le_length (by omega)],
          fun _ => lower u hu (by omega)⟩
      · exact ⟨hv, by omega, by rw [take, split, toList_append, List.take_append, List.take_of_length_le (by omega),
          List.append_assoc, Nat.sub_sub], fun _ => lower v hv (by omega)⟩
  -- Both words of the state are factors of `w`, so their codes stay short.
  have last : PTime e fun a => (step a)^[(w a).parts.length + 1] (⟨[]⟩, w a) := by
    refine .iterate_of_invariant ((smallIf_isInfix hw).prod (.mem (ptime_parts hw))) (fun a i _ => ?_)
      (by simp only [step, splits]; polytime) (by polytime) (by polytime)
    obtain ⟨mem, -, take, -⟩ := inv a i _ rfl
    exact ⟨(List.IsPrefix.trans ⟨_, take.symm⟩ (List.take_prefix ..)).isInfix, mem⟩
  obtain ⟨s, hs, eq⟩ : ∃ s, PTime e s ∧ ∀ a, (step a)^[(w a).parts.length + 1] (⟨[]⟩, w a) = s a :=
    ⟨_, last, fun _ => rfl⟩
  refine .congr (f := fun a => if (s a).1.length < k a then (s a).1 ++ (s a).2 else (s a).1) (by polytime)
    fun a => Word.ext ?_
  obtain ⟨-, le, take, rank⟩ := inv a _ _ (eq a)
  rw [toList_take, take]
  split_ifs with h
  · rw [List.take_of_length_le (show (s a).2.length ≤ _ by omega), toList_append]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h), List.take_zero, List.append_nil]

@[ptime] theorem ptime_drop (hw : PTime e w) (hk : BTime e k) : PTime e fun a => (w a).drop (k a) :=
  .congr (f := fun a => ((w a).reverse.take ((w a).length - k a)).reverse) (by polytime) fun a =>
    Word.ext (by simp [← List.reverse_drop])

@[ptime] theorem ptime_get? (hw : PTime e w) (hk : BTime e k) : PTime e fun a => (w a).get? (k a) :=
  (ptime_head? (ptime_drop hw hk)).congr (by simp)

@[ptime] theorem ptime_flatMap {f : α → β → Word γ} (hw : PTime e w)
    (hf : PTime (ext e fun _ => β) fun x => f x.1 x.2) : PTime e fun a => (w a).flatMap (f a) :=
  .congr (f := fun a => (w a).transduce (fun s _ => s) (fun _ x => f a x) true) (by polytime) fun a => Word.ext <| by
    simp only [toList_flatMap, toList_transduce]
    induction (w a).toList <;> simp [MappingClasses.transduce, *]

@[ptime] theorem ptime_map {f : α → β → γ} (hw : PTime e w) (hf : PTime (ext e fun _ => β) fun x => f x.1 x.2) :
    PTime e fun a => (w a).map (f a) :=
  .congr (f := fun a => (w a).flatMap fun x => ⟨[f a x]⟩) (by polytime) fun _ => Word.ext List.map_eq_flatMap

@[ptime] theorem ptime_filter (hw : PTime e w) (hp : PTime (ext e fun _ => β) fun x => p x.1 x.2) :
    PTime e fun a => (w a).filter (p a) :=
  .congr (f := fun a => (w a).flatMap fun x => ⟨[x].filter (p a)⟩) (by polytime) fun a => Word.ext <| by
    simp only [toList_filter, toList_flatMap, ← List.filter_flatMap, List.flatMap_singleton']

@[ptime] theorem btime_countP (hw : PTime e w) (hp : PTime (ext e fun _ => β) fun x => p x.1 x.2) :
    BTime e fun a => (w a).countP (p a) :=
  (btime_length (ptime_filter hw hp)).congr fun _ => List.countP_eq_length_filter

@[ptime] theorem btime_findIdx (hw : PTime e w) (hp : PTime (ext e fun _ => β) fun x => p x.1 x.2) :
    BTime e fun a => (w a).findIdx (p a) := by
  refine .of_pdec_le (.congr (p := fun x => x.2.val ≤ (w x.1).length ∧ ((w x.1).take x.2.val).filter (p x.1) = ⟨[]⟩)
    (by polytime) fun ⟨a, ⟨k⟩⟩ => ?_) (btime_length hw) fun _ => List.findIdx_le_length
  simp only [findIdx, length, Word.ext_iff, toList_filter, toList_take]
  induction (w a).toList generalizing k with
  | nil => simp
  | cons x l ih => cases k <;> cases h : p a x <;> simp [List.findIdx_cons, -List.filter_eq_nil_iff, h, ih]

/-- A sum over the letters is the difference of the lengths of two words. -/
@[ptime] theorem btime_sum {f : α → β → ℤ} (hw : PTime e w) (hf : BTime (ext e fun _ => β) fun x => f x.1 x.2) :
    BTime e fun a => (w a).sum (f a) := by
  refine .of_sub (m := fun a => ((w a).flatMap fun x => (mk [x]).pow (f a x).toNat).length)
    (n := fun a => ((w a).flatMap fun x => (mk [x]).pow (-f a x).toNat).length) (by polytime) (by polytime) fun a => ?_
  simp only [sum, length, toList_flatMap, toList_pow, List.flatten_replicate_singleton]
  induction (w a).toList with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_replicate]
    omega

/-- The longest common prefix is found by binary search, since equal words have equal codes. -/
@[ptime] theorem btime_commonPrefixLength (hu : PTime e u) (hv : PTime e v) :
    BTime e fun a => (u a).commonPrefixLength (v a) :=
  .of_pdec_le (.congr
    (p := fun x => x.2.val ≤ (u x.1).length ∧ x.2.val ≤ (v x.1).length ∧ (u x.1).take x.2.val = (v x.1).take x.2.val)
    (by polytime) (by simp [le_commonPrefixLength_iff, Word.ext_iff])) (btime_length hu)
    fun _ => (le_commonPrefixLength_iff.1 le_rfl).1

end Word

end MappingClasses
