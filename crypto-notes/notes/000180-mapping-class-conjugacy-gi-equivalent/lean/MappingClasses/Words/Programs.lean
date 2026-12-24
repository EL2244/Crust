import Shared.Complexity.PolyTime

/-!
# Straight-line programs

A straight-line program is a list of rules. Each rule defines a word and stores it under a name, which we call a
*register*. The right side of a rule is a *phrase*, that is, a product of letters and registers. The rule that is
carried out last stands first, and all registers are empty at the start, so every list of rules has a meaning.

The word of a program can be exponentially long. A homomorphism can nevertheless be evaluated on it in polynomial time,
one rule after the other, provided that its values are *short*: their codes have polynomial length (`ptime_fold`).
-/

noncomputable section

namespace MappingClasses

open Complexity

namespace StraightLine

/-- A product of registers from `ι` and letters from `β`. -/
abbrev Phrase (ι β : Type) : Type := List (ι ⊕ β)

/-- Each rule is a register and the phrase that is assigned to it. -/
abbrev Rules (ι β : Type) : Type := List (ι × Phrase ι β)

/-- The rules, and the phrase that is the result. -/
abbrev Program (ι β : Type) : Type := Rules ι β × Phrase ι β

variable {ι κ β : Type}

/-- The word of a phrase, when the registers hold the words `val`. -/
def spell (val : ι → List β) (r : Phrase ι β) : List β := r.flatMap (Sum.elim val fun x => [x])

@[simp] theorem spell_nil (val : ι → List β) : spell val [] = [] := rfl

@[simp] theorem spell_cons (val : ι → List β) (s : ι ⊕ β) (r : Phrase ι β) :
    spell val (s :: r) = s.elim val (fun x => [x]) ++ spell val r := rfl

@[simp] theorem spell_append (val : ι → List β) (r r' : Phrase ι β) :
    spell val (r ++ r') = spell val r ++ spell val r' := List.flatMap_append

@[simp] theorem spell_map_inr (val : ι → List β) (l : List β) : spell val (l.map .inr) = l := by
  induction l <;> simp [*]

theorem spell_congr {val val' : ι → List β} {r : Phrase ι β} (h : ∀ i, .inl i ∈ r → val i = val' i) :
    spell val r = spell val' r :=
  List.flatMap_congr (Sum.forall.2 ⟨h, fun _ _ => rfl⟩)

variable [DecidableEq ι] [DecidableEq κ]

/-- What the registers hold after the rules have been carried out. -/
def contents : Rules ι β → ι → List β
  | [], _ => []
  | rule :: R, i => if i = rule.1 then spell (contents R) rule.2 else contents R i

/-- The word of a program. -/
def word (P : Program ι β) : List β := spell (contents P.1) P.2

omit [DecidableEq ι] in
theorem countP_rank_lt {l : List ι} (rank : ι → ℕ) {j : ι} {n : ℕ} (mem : j ∈ l) (lt : rank j < n) :
    l.countP (rank · < rank j) < l.countP (rank · < n) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem mem
  have mono (l : List ι) : l.countP (rank · < rank j) ≤ l.countP (rank · < n) := List.countP_mono_left (by grind)
  have := Nat.add_le_add (mono p) (mono q)
  simp [lt]
  omega

/-- Given rules in no particular order, we go through them as many times as there are rules. -/
def passes (names : List ι) (rule : ι → Phrase ι β) : Rules ι β :=
  (List.replicate names.length (names.map fun i => (i, rule i))).flatten

/-- If the rules are not circular, then these passes leave the right word in every register. -/
theorem contents_passes {names : List ι} {rule : ι → Phrase ι β} (val : ι → List β) (rank : ι → ℕ)
    (closed : ∀ i ∈ names, ∀ j, .inl j ∈ rule i → j ∈ names ∧ rank j < rank i)
    (solves : ∀ i ∈ names, spell val (rule i) = val i) {i : ι} (mem : i ∈ names) :
    contents (passes names rule) i = val i := by
  suffices ∀ d, ∀ i ∈ names, names.countP (rank · < rank i) < d →
      contents (List.replicate d (names.map fun i => (i, rule i))).flatten i = val i from
    this _ i mem ((countP_rank_lt rank mem (Nat.lt_succ_self _)).trans_le List.countP_le_length)
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons]
    generalize List.flatten _ = R at ih ⊢
    suffices ∀ l : List ι, ∀ i ∈ names, names.countP (rank · < rank i) < (if i ∈ l then d + 1 else d) →
        contents (l.map (fun i => (i, rule i)) ++ R) i = val i from fun i mem lt => this _ i mem (by rwa [ite_eq_left mem])
    intro l
    induction l with
    | nil => simpa using ih
    | cons k l ih =>
      intro i mem lt
      simp only [List.map_cons, List.cons_append, contents]
      split_ifs with h
      · subst h
        refine (spell_congr fun j hj => ih j (closed i mem j hj).1 ?_).trans (solves i mem)
        have := countP_rank_lt rank (closed i mem j hj).1 (closed i mem j hj).2
        split_ifs at lt ⊢ <;> omega
      · exact ih i mem (by simpa [h] using lt)

/-! ## The symbols of a program -/

/-- Everything that is written in a program. -/
def symbols (P : Program ι β) : Phrase ι β := P.2 ++ P.1.flatMap fun rule => .inl rule.1 :: rule.2

omit [DecidableEq ι] in
theorem symbols_cons (rule : ι × Phrase ι β) (R : Rules ι β) (r : Phrase ι β) :
    symbols (rule :: R, r) = r ++ .inl rule.1 :: symbols (R, rule.2) := by
  simp [symbols]

/-- Induction on the way in which a program spells its word. -/
theorem word_induction {motive : Program ι β → Prop} (nil : ∀ R, motive (R, [])) (letter : ∀ R x, motive (R, [.inr x]))
    (unset : ∀ i, motive ([], [.inl i]))
    (call : ∀ rule R i, motive (R, if i = rule.1 then rule.2 else [.inl i]) → motive (rule :: R, [.inl i]))
    (cons : ∀ R s t r, motive (R, [s]) → motive (R, t :: r) → motive (R, s :: t :: r)) (P : Program ι β) :
    motive P := by
  have phrase (R) (h : ∀ i, motive (R, [.inl i])) (r) : motive (R, r) := by
    have one (s) : motive (R, [s]) := s.rec h (letter R)
    induction r with
    | nil => exact nil R
    | cons s r ih => cases r; exacts [one s, cons _ _ _ _ (one s) ih]
  obtain ⟨R, r⟩ := P
  induction R generalizing r with
  | nil => exact phrase _ unset r
  | cons rule R ih => exact phrase _ (fun i => call _ _ _ (ih _)) r

theorem word_call (rule : ι × Phrase ι β) (R : Rules ι β) (i : ι) :
    word (rule :: R, [.inl i]) = word (R, if i = rule.1 then rule.2 else [.inl i]) := by
  split_ifs <;> simp [word, contents, *]

theorem word_cons (R : Rules ι β) (s : ι ⊕ β) (r : Phrase ι β) : word (R, s :: r) = word (R, [s]) ++ word (R, r) := by
  simp [word]

theorem mem_symbols_of_mem_word {P : Program ι β} {x : β} : x ∈ word P → .inr x ∈ symbols P := by
  induction P using word_induction with
  | call rule R i ih => rw [word_call]; grind [symbols]
  | cons R s t r h h' => rw [word_cons]; grind [symbols]
  | _ => simp +contextual [word, symbols, contents]

/-- A word is at most exponentially longer than its program. -/
theorem length_word_le (P : Program ι β) : (word P).length ≤ 2 ^ (symbols P).length := by
  induction P using word_induction with
  | call rule R i ih =>
    rw [word_call]
    refine ih.trans (Nat.pow_le_pow_right Nat.two_pos ?_)
    split_ifs <;> simp [symbols] <;> omega
  | cons R s t r h h' =>
    have := h.trans (Nat.pow_le_pow_right Nat.two_pos (show _ ≤ (symbols (R, t :: r)).length by simp [symbols]))
    rw [word_cons, List.length_append, show symbols (R, s :: t :: r) = s :: symbols (R, t :: r) from rfl,
      List.length_cons]
    omega
  | _ => simp [word, contents, Nat.one_le_two_pow]

/-! ## Products -/

/-- The same rules with other registers. -/
def rename (φ : ι → κ) (R : Rules ι β) : Rules κ β := R.map fun rule => (φ rule.1, rule.2.map (Sum.map φ id))

omit [DecidableEq ι] [DecidableEq κ] in
theorem spell_map (φ : ι → κ) (val : κ → List β) (r : Phrase ι β) :
    spell val (r.map (Sum.map φ id)) = spell (fun i => val (φ i)) r := by
  induction r with
  | nil => rfl
  | cons s r ih => cases s <;> simp [ih]

/-- A program for the product of two words. -/
def concat (P : Program ι β) (Q : Program κ β) : Program (ι ⊕ κ) β :=
  (rename .inl P.1 ++ rename .inr Q.1, P.2.map (Sum.map .inl id) ++ Q.2.map (Sum.map .inr id))

theorem word_concat (P : Program ι β) (Q : Program κ β) : word (concat P Q) = word P ++ word Q := by
  suffices ∀ (R : Rules ι β) (S : Rules κ β),
      contents (rename .inl R ++ rename .inr S) = Sum.elim (contents R) (contents S) by
    simp [word, concat, this, spell_map]
  intro R S
  induction R with
  | nil => induction S <;> funext i <;> cases i <;> simp_all [rename, contents, spell_map]
  | cons rule R ih => funext i; cases i <;> simp_all [rename, contents, spell_map]

/-! ## Short values -/

variable {α : Type*} {e : α → Tree} {M N : α → Type} [∀ a, Coded (M a)] [∀ a, Coded (N a)] {Small : ∀ a, M a → Prop}

/-- A polynomial-time function takes short arguments to short values. -/
theorem smallIf_image (h : SmallIf e Small) (f : ∀ a, M a → N a) (hf : PTime (ext e M) fun p => f p.1 p.2) :
    SmallIf e fun a y => ∃ x, Small a x ∧ f a x = y := by
  obtain ⟨k, hk, le⟩ := h
  obtain ⟨b, hb, le'⟩ := PBound.uniform (m := fun a x => (enc (f a x)).size) hf.size hk
  exact ⟨b, hb, fun a _ ⟨x, hx, eq⟩ => eq ▸ le' a x (le a x hx)⟩

theorem smallIf_or {Small' : ∀ a, M a → Prop} (h : SmallIf e Small) (h' : SmallIf e Small') :
    SmallIf e fun a x => Small a x ∨ Small' a x := by
  obtain ⟨b, hb, le⟩ := h
  obtain ⟨b', hb', le'⟩ := h'
  exact ⟨_, hb.add hb', fun a x hx =>
    hx.elim (fun h => (le a x h).trans (by omega)) fun h => (le' a x h).trans (by omega)⟩

variable [Coded ι] [Coded β]

omit [DecidableEq ι] in
/-- A program is short if it has few symbols and each of them is short. -/
theorem smallIf_program {n : α → ℕ} {Register : α → ι → Prop} {Letter : α → β → Prop} (hn : PBound e n)
    (registers : SmallIf e Register) (letters : SmallIf e Letter) :
    SmallIf e fun a (P : Program ι β) =>
      (symbols P).length ≤ n a ∧ (∀ i, .inl i ∈ symbols P → Register a i) ∧ ∀ x, .inr x ∈ symbols P → Letter a x := by
  have phrase := SmallIf.list hn <| (smallIf_or (M := fun _ => ι ⊕ β)
    (smallIf_image registers (fun _ i => .inl i) (by polytime))
    (smallIf_image letters (fun _ x => .inr x) (by polytime))).mono (Q := fun a => Sum.elim (Register a) (Letter a))
      fun a s => by cases s <;> simp
  refine ((SmallIf.list hn (registers.prod phrase)).prod phrase).mono fun a P ⟨few, hι, hβ⟩ => ?_
  have part {r : Phrase ι β} (h : r.Sublist (symbols P)) : r.length ≤ n a ∧ ∀ s ∈ r, s.elim (Register a) (Letter a) :=
    ⟨h.length_le.trans few, fun s hs => by cases s; exacts [hι _ (h.subset hs), hβ _ (h.subset hs)]⟩
  refine ⟨⟨le_trans ?_ few, fun rule mem => ?_⟩, part (List.sublist_append_left ..)⟩
  · have (R : Rules ι β) : ∀ r, R.length ≤ (symbols (R, r)).length := by
      induction R with
      | nil => simp
      | cons rule R ih => intro r; have := ih rule.2; simp [symbols_cons]; omega
    exact this P.1 P.2
  · have sub : (.inl rule.1 :: rule.2).Sublist (symbols P) :=
      (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun rule : ι × _ => Sum.inl rule.1 :: rule.2) mem)).trans
        (List.sublist_append_right P.2 _)
    exact ⟨hι _ (sub.subset List.mem_cons_self), part ((List.sublist_cons_self ..).trans sub)⟩

/-! ## Evaluating a homomorphism -/

section
variable {X : Type} (mul : X → X → X) (one : X) (of : β → X)

/-- The value of a phrase, given a table of the values of the registers. -/
def value (table : List (ι × X)) (r : Phrase ι β) : X :=
  r.foldr (fun s m => mul (s.elim (fun i => (table.lookup i).getD one) of) m) one

/-- The table of the values of the registers. -/
def values (R : Rules ι β) : List (ι × X) :=
  R.foldr (fun rule table => (rule.1, value mul one of table rule.2) :: table) []

omit [Coded ι] [Coded β] in
/-- Evaluating a homomorphism `F` rule by rule gives its value on the word. -/
theorem value_values (F : List β → X) (P : Program ι β)
    (append : ∀ u v, u ++ v <:+: word P → mul (F u) (F v) = F (u ++ v)) :
    value mul (F []) (F [·]) (values mul (F []) (F [·]) P.1) P.2 = F (word P) := by
  have phrase {table : List (ι × X)} {val : ι → List β}
      (h : ∀ i, val i <:+: word P → (table.lookup i).getD (F []) = F (val i)) (r) (factor : spell val r <:+: word P) :
      value mul (F []) (F [·]) table r = F (spell val r) := by
    induction r with
    | nil => rfl
    | cons s r ih =>
      rw [spell_cons] at factor ⊢
      rw [← append _ _ factor, ← ih ((List.suffix_append ..).isInfix.trans factor)]
      cases s with
      | inl i => exact congrArg (mul · _) (h i ((List.prefix_append ..).isInfix.trans factor))
      | inr x => rfl
  refine phrase ?_ _ (List.infix_refl _)
  generalize P.1 = R
  induction R with
  | nil => exact fun _ _ => rfl
  | cons rule R ih =>
    intro i
    by_cases h : i = rule.1
    · simpa [contents, values, h] using phrase ih rule.2
    · simpa [contents, values, h, List.lookup_cons, beq_false_of_ne h] using ih i

end

/-- A homomorphism can be evaluated on the word of a program, if its values on the factors of that word are short. -/
theorem ptime_fold {P : α → Program ι β} (F : ∀ a, List β → M a) (mul : ∀ a, M a → M a → M a)
    (append : ∀ a u v, u ++ v <:+: word (P a) → mul a (F a u) (F a v) = F a (u ++ v)) (small : SmallIf e Small)
    (factor : ∀ a u, u <:+: word (P a) → Small a (F a u)) (hP : PTime e P) (nil : PTime e fun a => F a [])
    (letter : PTime (ext e fun _ => β) fun p => F p.1 [p.2])
    (hmul : PTime (ext e fun a => M a × M a) fun p => mul p.1 p.2.1 p.2.2) : PTime e fun a => F a (word (P a)) := by
  -- A register that the result does not use may have a long value, so we discard long products.
  obtain ⟨b₀, hb₀, le₀⟩ := small
  obtain ⟨b, hb, le⟩ := hb₀.exists_ptime
  have short (a u) (h : u <:+: word (P a)) : codeLength (F a u) ≤ b a :=
    codeLength_eq (F a u) ▸ (le₀ a _ (factor a u h)).trans (le a)
  obtain ⟨mul', hmul', append', short'⟩ : ∃ mul' : ∀ a, M a → M a → M a,
      (PTime (ext e fun a => M a × M a) fun p => mul' p.1 p.2.1 p.2.2) ∧
      (∀ a u v, u ++ v <:+: word (P a) → mul' a (F a u) (F a v) = F a (u ++ v)) ∧
      ∀ a x y, codeLength (mul' a x y) ≤ b a :=
    ⟨fun a x y => if codeLength (mul a x y) ≤ b a then mul a x y else F a [],
      .ite (.leNat hmul.codeLength hb.weaken) hmul nil.weaken, fun a u v h => by simp [append a u v h, short a _ h],
      fun a x y => by beta_reduce; split_ifs with h; exacts [h, short a _ List.nil_infix]⟩
  have capped : SmallIf e fun a (m : M a) => codeLength m ≤ b a := ⟨b, hb.pbound, fun _ m h => codeLength_eq m ▸ h⟩
  have value_le (a) (table : List (ι × M a)) (r) : codeLength (value (mul' a) (F a []) (F a [·]) table r) ≤ b a := by
    cases r; exacts [short a _ List.nil_infix, short' ..]
  -- With this cap, the loop through a phrase and the loop through the rules both have short states.
  have hvalue : PTime (ext e fun a => List (ι × M a) × Phrase ι β) fun p =>
      value (mul' p.1) (F p.1 []) (F p.1 [·]) p.2.1 p.2.2 :=
    .listRecursion (α := Σ a, List (ι × M a) × Phrase ι β) (σ := fun p => value (mul' p.1) (F p.1 []) (F p.1 [·]) p.2.1)
      (fun p s _ m => mul' p.1 (s.elim (fun i => (p.2.1.lookup i).getD (F p.1 [])) (F p.1 [·])) m) (fun _ _ _ => rfl)
      (P := fun p m => codeLength m ≤ b p.1) ⟨_, hb.weaken.pbound, fun _ m h => codeLength_eq m ▸ h⟩
      (fun p r _ => value_le ..) (by polytime) nil.weaken (by polytime)
  have hvalues : PTime e fun a => values (mul' a) (F a []) (F a [·]) (P a).1 := by
    refine .listRecursion (σ := fun a => values (mul' a) (F a []) (F a [·]))
      (fun a rule _ table => (rule.1, value (mul' a) (F a []) (F a [·]) table rule.2) :: table) (fun _ _ _ => rfl)
      (.list (n := fun a => (P a).1.length) (by polytime)
        ((SmallIf.mem (l := fun a => (P a).1.map (·.1)) (by polytime)).prod capped)) (fun a R suffix => ?_) hP.fst .nil
      (by polytime)
    have (R : Rules ι β) : (values (mul' a) (F a []) (F a [·]) R).map Prod.fst = R.map Prod.fst ∧
        ∀ x : ι × M a, x ∈ values (mul' a) (F a []) (F a [·]) R → codeLength x.2 ≤ b a := by
      induction R with
      | nil => simp [values]
      | cons rule R ih => exact ⟨congrArg (rule.1 :: ·) ih.1, List.forall_mem_cons.2 ⟨value_le .., ih.2⟩⟩
    have sub := suffix.map Prod.fst
    rw [← (this R).1] at sub
    exact ⟨by simpa using sub.length_le, fun x hx => ⟨sub.subset (List.mem_map_of_mem hx), (this R).2 x hx⟩⟩
  exact .congr (by polytime) fun a => (value_values (mul' a) (F a) (P a) (append' a)).symm

variable {P : α → Program ι β}

/-- The length of the word can be computed, in binary. -/
theorem btime_length_word (hP : PTime e P) : BTime e fun a => (word (P a)).length :=
  ptime_fold (fun _ u => Binary.mk u.length) (fun _ m n => ⟨m.val + n.val⟩) (by simp)
    (.le_binary (n := fun a => 2 ^ (symbols (P a)).length) (by polytime))
    (fun _ _ h => h.length_le.trans (length_word_le _)) hP (.const _) (.const (Binary.mk 1)) (by polytime)

/-- So can the set of its letters. -/
theorem ptime_toFinset_word [DecidableEq β] (hP : PTime e P) : PTime e fun a => (word (P a)).toFinset := by
  have hL : PTime e fun a => (symbols (P a)).filterMap Sum.getRight? := by polytime
  refine ptime_fold (fun _ u => u.toFinset) (fun _ s t => s ∪ t) (fun _ _ _ _ => List.toFinset_append.symm)
    (smallIf_image (.list hL.length.pbound (.mem hL)) (fun _ l => l.toFinset) (by polytime))
    (fun a u h => ⟨((symbols (P a)).filterMap Sum.getRight?).filter (· ∈ u),
      ⟨List.length_filter_le .., fun _ => List.mem_of_mem_filter⟩, ?_⟩) hP (.const _) (by polytime) (by polytime)
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun hx => List.mem_filterMap.2 ⟨_, mem_symbols_of_mem_word (h.subset hx), rfl⟩

end StraightLine

end MappingClasses
