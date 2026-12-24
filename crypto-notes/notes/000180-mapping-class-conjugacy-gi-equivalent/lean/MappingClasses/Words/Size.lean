import MappingClasses.Words.Code
import MappingClasses.Words.Cheap

/-!
# Cheap words have short codes

The cost of a word and the length of its code are bounded by polynomials in each other (`Word.smallIf_cheap` and
`Word.cheap`). The point is that cutting, which costs nothing, does not lengthen a program by much. This is Hagenah's
argument. A *derivation* of a word is a binary tree of products, with letters at its leaves. Cutting the word takes one
new rule for each level of the tree, and makes it no deeper. So `n` cuts and products need only about `n ^ 2` rules.
-/

noncomputable section

namespace MappingClasses

open Complexity

open StraightLine

variable {α : Type*} {e : α → Tree} {β γ : Type} [Coded β] [Coded γ]

namespace StraightLine

/-- The registers below `n` of a program with `3 * n` short symbols hold all the words in `G`. -/
def Built (n : ℕ) (G : Set (List β)) : Prop := ∃ R : Rules ℕ β, (symbols (R, [])).length ≤ 3 * n ∧
  (∀ s ∈ symbols (R, []), s.elim id codeLength ≤ n) ∧ ∀ w ∈ G, ∃ i < n, contents R i = w

/-- The word has a derivation of depth at most `d` that stays in `G`. -/
inductive Derives (G : Set (List β)) : ℕ → List β → Prop
  | leaf {d w} : w ∈ G → w.length ≤ 1 → Derives G d w
  | node {d u v} : u ++ v ∈ G → Derives G d u → Derives G d v → Derives G (d + 1) (u ++ v)

variable {n m d : ℕ} {G G' : Set (List β)} {u v w : List β}

omit [Coded β] in
theorem Derives.mem (h : Derives G d w) : w ∈ G := by cases h <;> assumption

omit [Coded β] in
theorem Derives.mono (h : Derives G d w) (sub : G ⊆ G') (le : d ≤ m) : Derives G' m w := by
  induction h generalizing m with
  | leaf mem short => exact .leaf (sub mem) short
  | node mem _ _ ih ih' =>
    obtain _ | m := m
    exacts [by omega, .node (sub mem) (ih (by omega)) (ih' (by omega))]

theorem Built.mono (h : Built n G) (le : n ≤ m) : Built m G :=
  let ⟨R, few, short, holds⟩ := h
  ⟨R, by omega, fun s hs => (short s hs).trans le, fun w hw => (holds w hw).imp fun _ => .imp_left (·.trans_le le)⟩

theorem Built.insert (h : Built n G) (new : (∃ x, codeLength x ≤ n ∧ w = [x]) ∨ ∃ u ∈ G, ∃ v ∈ G, w = u ++ v) :
    Built (n + 1) (insert w G) := by
  obtain ⟨R, few, short, holds⟩ := h
  obtain ⟨r, two, small, rfl⟩ :
      ∃ r : Phrase ℕ β, r.length ≤ 2 ∧ (∀ s ∈ r, s.elim id codeLength ≤ n) ∧ spell (contents R) r = w := by
    obtain ⟨x, le, rfl⟩ | ⟨u, hu, v, hv, rfl⟩ := new
    · exact ⟨[.inr x], by simp, by simpa using le, rfl⟩
    · obtain ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩ := holds u hu, holds v hv
      exact ⟨[.inl i, .inl j], by simp, by simp [hi.le, hj.le], by simp⟩
  have eq : symbols ((n, r) :: R, []) = .inl n :: (r ++ symbols (R, [])) := rfl
  refine ⟨(n, r) :: R, by simp [eq]; omega, fun s hs => Nat.le_succ_of_le ?_, ?_⟩
  · obtain rfl | hs := List.mem_cons.1 (eq ▸ hs)
    exacts [le_rfl, (List.mem_append.1 hs).elim (small s) (short s)]
  · rintro w (rfl | hw)
    · exact ⟨n, by omega, ite_eq_left rfl⟩
    · obtain ⟨i, hi, rfl⟩ := holds w hw
      exact ⟨i, by omega, ite_eq_right hi.ne⟩

/-- Cutting a word in two adds one product on each level. -/
theorem Derives.cut (h : Derives G d w) (built : Built n G) (nil : [] ∈ G) (eq : u ++ v = w) :
    ∃ G', G ⊆ G' ∧ Built (n + d) G' ∧ Derives G' d u ∧ Derives G' d v := by
  induction h generalizing u v with
  | leaf mem short =>
    subst eq
    obtain rfl | rfl : u = [] ∨ v = [] := by simp only [← List.length_eq_zero_iff]; simp at short; omega
    · exact ⟨G, subset_rfl, built.mono (by omega), .leaf nil (by simp), .leaf mem short⟩
    · exact ⟨G, subset_rfl, built.mono (by omega), by simpa using leaf mem short, .leaf nil (by simp)⟩
  | node _ left right ih ih' =>
    obtain ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ := List.append_eq_append_iff.1 eq
    · obtain ⟨G', sub, built, hu, hx⟩ := ih rfl
      exact ⟨_, fun _ h => .inr (sub h), built.insert (.inr ⟨_, hx.mem, _, sub right.mem, rfl⟩),
        hu.mono (fun _ => .inr) (by omega),
        .node (.inl rfl) (hx.mono (fun _ => .inr) le_rfl) (right.mono (fun _ h => .inr (sub h)) le_rfl)⟩
    · obtain ⟨G', sub, built, hx, hv⟩ := ih' rfl
      exact ⟨_, fun _ h => .inr (sub h), built.insert (.inr ⟨_, sub left.mem, _, hx.mem, rfl⟩),
        .node (.inl rfl) (left.mono (fun _ h => .inr (sub h)) le_rfl) (hx.mono (fun _ => .inr) le_rfl),
        hv.mono (fun _ => .inr) (by omega)⟩

theorem Derives.factor (h : Derives G d w) (built : Built n G) (nil : [] ∈ G) (factor : u <:+: w) :
    ∃ G', G ⊆ G' ∧ Built (n + d + d) G' ∧ Derives G' d u := by
  obtain ⟨p, q, eq⟩ := factor
  obtain ⟨G', sub, built, h, -⟩ := h.cut built nil eq
  obtain ⟨G'', sub', built, -, h⟩ := h.cut built (sub nil) rfl
  exact ⟨G'', sub.trans sub', built, h⟩

/-- **Hagenah's bound.** A word of cost `n` has a program of size quadratic in `n`. -/
theorem exists_built_of_cheap (h : Cheap n {w}) : ∃ G, Built (2 * n * n + 1 + n + n) G ∧ w ∈ G := by
  suffices ∀ {S : Set (List β)}, Cheap n S →
      ∃ G, [] ∈ G ∧ Built (2 * n * n + 1) G ∧ ∀ u ∈ S, ∃ v, Derives G n v ∧ u <:+: v by
    obtain ⟨G, nil, built, all⟩ := this h
    obtain ⟨v, hv, factor⟩ := all w rfl
    obtain ⟨G', -, built, hw⟩ := hv.factor built nil factor
    exact ⟨G', built, hw.mem⟩
  clear h
  intro S h
  induction h with
  | nil =>
    exact ⟨{[]}, rfl, ⟨[], by simp [symbols, contents]⟩, fun u hu => ⟨u, .leaf hu (by simp_all), List.infix_refl u⟩⟩
  | @letter n S x _ ih =>
    obtain ⟨G, nil, built, all⟩ := ih
    have := codeLength_pos x
    refine ⟨insert [x] G, .inr nil, ((built.mono (m := 2 * n * n + codeLength x) (by omega)).insert
      (.inl ⟨x, by omega, rfl⟩)).mono (by nlinarith), ?_⟩
    rintro u (rfl | hu)
    · exact ⟨_, .leaf (.inl rfl) le_rfl, List.infix_refl _⟩
    · exact (all u hu).imp fun _ => .imp_left (·.mono (fun _ => .inr) (by omega))
  | @append n S u v _ hu hv ih =>
    obtain ⟨G, nil, built, all⟩ := ih
    obtain ⟨⟨u', hu', left⟩, v', hv', right⟩ := all u hu, all v hv
    obtain ⟨G₁, sub₁, built, hu⟩ := hu'.factor built nil left
    obtain ⟨G₂, sub₂, built, hv⟩ := (hv'.mono sub₁ le_rfl).factor built (sub₁ nil) right
    refine ⟨insert (u ++ v) G₂, .inr (sub₂ (sub₁ nil)),
      (built.insert (.inr ⟨_, sub₂ hu.mem, _, hv.mem, rfl⟩)).mono (by grind), ?_⟩
    rintro x (rfl | hx)
    · exact ⟨_, .node (.inl rfl) (hu.mono (fun _ h => .inr (sub₂ h)) le_rfl) (hv.mono (fun _ => .inr) le_rfl),
        List.infix_refl _⟩
    · exact (all x hx).imp fun _ => .imp_left (·.mono (fun _ h => .inr (sub₂ (sub₁ h))) (by omega))
  | factors _ le sub ih =>
    obtain ⟨G, nil, built, all⟩ := ih
    refine ⟨G, nil, built.mono (by gcongr), fun u hu => ?_⟩
    obtain ⟨v, hv, factor⟩ := sub u hu
    exact (all v hv).imp fun _ => .imp (·.mono subset_rfl le) factor.trans

end StraightLine

namespace Word

variable {w : α → Word β} {n : α → ℕ}

/-- A word of polynomial cost has a code of polynomial length. -/
theorem smallIf_cheap (hn : PBound e n) : SmallIf e fun a (w : Word β) => Cheap (n a) {w.toList} := by
  have hm : PBound e fun a => 2 * n a * n a + 1 + n a + n a :=
    (((((PBound.const 2).mul hn).mul hn).add (.const 1)).add hn).add hn
  refine (smallIf_image (smallIf_program (Letter := fun a (x : β) => codeLength x ≤ 2 * n a * n a + 1 + n a + n a)
    (((PBound.const 3).mul hm).add (.const 1)) (.le hm) ⟨_, hm, fun _ x h => codeLength_eq x ▸ h⟩)
    (fun _ P => Word.mk (word P)) (ptime_of_program .var fun _ => rfl)).mono fun a w h => ?_
  obtain ⟨G, ⟨R, few, short, holds⟩, mem⟩ := exists_built_of_cheap h
  obtain ⟨i, lt, eq⟩ := holds _ mem
  have all := (List.forall_mem_cons (a := Sum.inl i)).2 ⟨by exact lt.le, short⟩
  exact ⟨(R, [.inl i]), ⟨Nat.succ_le_succ few, fun j => all (.inl j), fun x => all (.inr x)⟩, by simp [word, eq]⟩

/-- Let a set `N u` of words be assigned to each word `u`. If the set of each part `x` of `w` can be built at a cost of
`c x` from the sets of its two halves, then `N w` costs the sum of these. We go through the parts in order of length. -/
theorem cheap_of_parts (w : Word β) (N : List β → Set (List γ)) (c : Word β → ℕ)
    (letter : ∀ x ∈ w.parts, x.toList.length ≤ 1 → Cheap (c x) (N x.toList))
    (append : ∀ u v, u ++ v ∈ w.parts → ∀ n S, Cheap n S → N u.toList ⊆ S → N v.toList ⊆ S →
      Cheap (n + c (u ++ v)) (N (u.toList ++ v.toList) ∪ S)) : Cheap (w.parts.map c).sum (N w.toList) := by
  have perm := w.parts.mergeSort_perm fun x y => y.toList.length ≤ x.toList.length
  have sorted := w.parts.pairwise_mergeSort (le := fun x y => y.toList.length ≤ x.toList.length) (by grind) (by grind)
  generalize w.parts.mergeSort _ = C at perm sorted
  suffices C ⊆ w.parts → (∀ x ∈ C, ∀ y ∈ w.parts, y.toList.length < x.toList.length → y ∈ C) →
      ∃ S, Cheap (C.map c).sum S ∧ ∀ x ∈ C, N x.toList ⊆ S by
    obtain ⟨S, cheap, all⟩ := this perm.subset fun _ _ y hy _ => perm.symm.subset hy
    exact cheap.mono (perm.map c).sum_nat.le (all w (perm.symm.subset w.mem_parts_self))
  clear perm
  induction sorted with
  | nil => exact fun _ _ => ⟨_, .nil, by simp⟩
  | @cons x C longest _ ih =>
    intro sub closed
    obtain ⟨mem, sub⟩ := List.cons_subset.1 sub
    obtain ⟨S, cheap, all⟩ := ih sub fun y hy z hz lt =>
      (List.mem_cons.1 (closed y (.tail _ hy) z hz lt)).resolve_left (by have := longest y hy; grind)
    refine ⟨N x.toList ∪ S, ?_, List.forall_mem_cons.2 ⟨fun _ => .inl, fun y hy _ h => .inr (all y hy h)⟩⟩
    by_cases short : x.toList.length ≤ 1
    · exact (letter x mem short).union cheap
    obtain ⟨u, hu, v, hv, left, right, rfl⟩ := exists_append_of_mem_parts mem (by omega)
    have earlier (y) (hy : y ∈ w.parts) (lt : y.toList.length < (u ++ v).toList.length) : N y.toList ⊆ S :=
      all y ((List.mem_cons.1 (closed _ List.mem_cons_self y hy lt)).resolve_left fun eq => lt.ne (by rw [eq]))
    exact (append u v mem _ S cheap (earlier u hu (by simpa [List.length_pos_iff] using right))
      (earlier v hv (by simpa [List.length_pos_iff] using left))).mono (by simp; omega) subset_rfl

/-- A cost at which the word can be built. It is polynomial in the length of the code. -/
@[irreducible] def cost (w : Word β) : ℕ :=
  w.parts.length * ((((symbols w.program).filterMap Sum.getRight?).map codeLength).sum + 1)

@[ptime] theorem ptime_cost (hw : PTime e w) : PTime e fun a => (w a).cost := by
  have := ptime_program hw
  simp only [cost]
  polytime [PTime.codeLength]

/-- A word can be built from its parts. -/
theorem cheap (w : Word β) : Cheap w.cost {w.toList} := by
  refine (w.cheap_of_parts (fun u => {u})
    (fun _ => (((symbols w.program).filterMap Sum.getRight?).map codeLength).sum + 1)
    ?_ fun u v _ n S h hu hv => (h.append (hu rfl) (hv rfl)).mono (by omega) fun _ => id).mono
    (by rw [cost, List.map_const', List.sum_replicate_nat]) subset_rfl
  rintro ⟨_ | ⟨x, _ | _⟩⟩ mem short
  · exact Cheap.nil.mono (by omega) subset_rfl
  · have : x ∈ (symbols w.program).filterMap Sum.getRight? := List.mem_filterMap.2
      ⟨_, mem_symbols_of_mem_word (w.word_program ▸ (isInfix_of_mem_parts mem).subset List.mem_cons_self), rfl⟩
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := codeLength) this)
    exact (Cheap.nil.letter x).mono (by omega) fun _ => .inl
  · simp at short

theorem cheap_list (l : List (Word β)) : Cheap (l.map cost).sum {u | ⟨u⟩ ∈ l} := by
  induction l with
  | nil => exact Cheap.nil.mono le_rfl fun _ h => nomatch h
  | cons w l ih => exact (w.cheap.union ih).mono le_rfl fun u h => (List.mem_cons.1 h).imp_left (congrArg toList)

/-- The factors of a compressed word have short codes. -/
theorem smallIf_isInfix (hw : PTime e w) : SmallIf e fun a (u : Word β) => u.toList <:+: (w a).toList :=
  (smallIf_cheap (ptime_cost hw).pbound).mono fun a u h => (w a).cheap.factors le_rfl (by simpa using h)

end Word

end MappingClasses
