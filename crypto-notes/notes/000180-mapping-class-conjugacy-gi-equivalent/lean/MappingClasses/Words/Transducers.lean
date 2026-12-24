import MappingClasses.Words.Recursion

/-!
# Running an automaton on a compressed word

An automaton with polynomially many states can be run on a compressed word in polynomial time. If it prints as it reads,
it is called a *transducer*, and what it prints is again a compressed word. For each rule of the program we keep a
table, which says for every state what the automaton does on reading the word of that rule.
-/

noncomputable section

namespace MappingClasses

open Complexity

open StraightLine

variable {α : Type*} {e : α → Tree} {β γ : Type}

theorem transduce_append {σ : Type} (step : σ → β → σ) (out : σ → β → List γ) (s : σ) (u v : List β) :
    transduce step out s (u ++ v) = transduce step out s u ++ transduce step out (u.foldl step s) v := by
  induction u generalizing s <;> simp [transduce, *]

namespace Word

private theorem foldl_mem {σ : Type} {step : σ → β → σ} {Q : List σ} {u w : List β} {q : σ}
    (closed : ∀ q ∈ Q, ∀ x ∈ w, step q x ∈ Q) (factor : u <:+: w) (mem : q ∈ Q) : u.foldl step q ∈ Q :=
  List.foldlRecOn u step mem fun q hq x hx => closed q hq x (factor.subset hx)

variable [Coded β] [Coded γ] {w : α → Word β}

@[ptime] theorem ptime_letters (hw : PTime e w) : PTime e fun a => (w a).letters := by
  classical
  exact (ptime_toFinset_word (ptime_program hw)).congr fun _ => Finset.ext (by simp)

variable {σ : α → Type} [∀ a, Coded (σ a)] {step : ∀ a, σ a → β → σ a} {out : ∀ a, σ a → β → Word γ} {s : ∀ a, σ a}

/-- Whatever a transducer prints on reading a factor has a short code. -/
theorem smallIf_transduce {Q : ∀ a, List (σ a)} (closed : ∀ a, ∀ q ∈ Q a, ∀ x ∈ (w a).toList, step a q x ∈ Q a)
    (hQ : PTime e Q) (hw : PTime e w) (hout : PTime (ext e fun a => σ a × β) fun x => out x.1 x.2.1 x.2.2) :
    SmallIf e fun a y => ∃ u, u <:+: (w a).toList ∧ ∃ q ∈ Q a, y = (mk u).transduce (step a) (out a) q := by
  have : PTime e fun a => sorted (w a).letters := ptime_letters hw
  let printed (a) : List (Word γ) := ⟨[]⟩ :: (Q a).flatMap fun q => (sorted (w a).letters).map fun x => out a q x
  refine (smallIf_normalForm (fun a u => {y | ∃ q ∈ Q a, y = ((mk u).transduce (step a) (out a) q).toList})
    (K := fun a => ((printed a).map cost).sum + (Q a).length) (PTime.pbound (by simp only [printed]; polytime)) hw
    (fun a u short factor => ?_) fun a u v factor n S cheap hu hv => ?_).mono
    fun a y ⟨u, factor, q, hq, eq⟩ => ⟨u, factor, q, hq, congrArg toList eq⟩
  · refine (cheap_list (printed a)).mono (by omega) ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain _ | ⟨x, _ | _⟩ := u
    · exact .head _
    · exact .tail _ (List.mem_flatMap.2 ⟨q, hq, List.mem_map.2
        ⟨x, by simpa using factor.subset List.mem_cons_self, by simp [MappingClasses.transduce]⟩⟩)
    · simp at short
  suffices ∀ l ⊆ Q a,
      Cheap (n + l.length) ({y | ∃ q ∈ l, y = ((mk (u ++ v)).transduce (step a) (out a) q).toList} ∪ S) from
    (this _ (List.Subset.refl _)).mono (by omega) subset_rfl
  intro l sub
  induction l with
  | nil => simpa using cheap
  | cons q l ih =>
    obtain ⟨hq, sub⟩ := List.cons_subset.1 sub
    refine ((ih sub).append (.inr (hu ⟨q, hq, rfl⟩))
      (.inr (hv ⟨_, foldl_mem (closed a) ((List.prefix_append ..).isInfix.trans factor) hq, rfl⟩))).mono le_rfl ?_
    rintro _ (⟨r, hr, rfl⟩ | h)
    · obtain rfl | hr := List.mem_cons.1 hr
      exacts [.inl (transduce_append ..), .inr (.inl ⟨r, hr, rfl⟩)]
    · exact .inr (.inr h)

/-- The last state of a transducer whose states stay in the list `Q`, and what it prints. -/
theorem ptime_foldl_transduce {Q : ∀ a, List (σ a)} (start : ∀ a, s a ∈ Q a)
    (closed : ∀ a, ∀ q ∈ Q a, ∀ x ∈ (w a).toList, step a q x ∈ Q a) (hQ : PTime e Q) (hw : PTime e w)
    (hstep : PTime (ext e fun a => σ a × β) fun x => step x.1 x.2.1 x.2.2)
    (hout : PTime (ext e fun a => σ a × β) fun x => out x.1 x.2.1 x.2.2) (hs : PTime e s) :
    PTime e fun a => ((w a).foldl (step a) (s a), (w a).transduce (step a) (out a) (s a)) := by
  classical
  obtain ⟨look, hlook, eq⟩ : ∃ look : ∀ a, List (σ a × Word γ) → σ a → σ a × Word γ,
      (PTime (ext e fun a => List (σ a × Word γ) × σ a) fun x => look x.1 x.2.1 x.2.2) ∧
      ∀ a f, ∀ q ∈ Q a, look a ((Q a).map f) q = f q :=
    ⟨fun a table q => table.getD ((Q a).idxOf q) (q, ⟨[]⟩), by polytime, fun a f q hq => by
      simp [List.idxOf_lt_length_of_mem hq]⟩
  let table (a) (u : List β) := (Q a).map fun q => (u.foldl (step a) q, (mk u).transduce (step a) (out a) q)
  have : PTime e fun a => table a (w a).toList := by
    refine ptime_recursion table (fun a x y => x.2.map fun r => ((look a y.2 r.1).1, r.2 ++ (look a y.2 r.1).2))
      (fun a u v _ _ factor => ?_)
      (.list hQ.length.pbound ((SmallIf.mem hQ).prod (smallIf_transduce closed hQ hw hout)))
      (fun a u factor => ⟨(List.length_map _).le,
        List.forall_mem_map.2 fun q hq => ⟨foldl_mem (closed a) factor hq, u, factor, q, hq, rfl⟩⟩) hw
      (.congr (f := fun a => (Q a).map (·, mk [])) (by polytime) fun _ => rfl)
      (.congr (f := fun x => (Q x.1).map fun q => (step x.1 q x.2, out x.1 q x.2)) (by polytime)
        (by simp [table, transduce, MappingClasses.transduce])) (by polytime)
    simp only [table, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    simp [eq a _ _ (foldl_mem (closed a) ((List.prefix_append ..).isInfix.trans factor) hq), Word.ext_iff,
      transduce_append]
  exact .congr (hlook.subst (f := fun a (x : List (σ a × Word γ) × σ a) => look a x.1 x.2) (this.pair hs))
    fun a => by simp [table, eq a _ _ (start a)]

/-- Running an automaton whose states stay in the list `Q`. -/
theorem ptime_foldl_of_mem {Q : ∀ a, List (σ a)} (start : ∀ a, s a ∈ Q a)
    (closed : ∀ a, ∀ q ∈ Q a, ∀ x ∈ (w a).toList, step a q x ∈ Q a) (hQ : PTime e Q) (hw : PTime e w)
    (hstep : PTime (ext e fun a => σ a × β) fun x => step x.1 x.2.1 x.2.2) (hs : PTime e s) :
    PTime e fun a => (w a).foldl (step a) (s a) :=
  (ptime_foldl_transduce (out := fun _ _ _ => (default : Word β)) start closed hQ hw hstep (.const _) hs).fst

/-- Running a transducer whose states stay in the list `Q`. -/
theorem ptime_transduce_of_mem {Q : ∀ a, List (σ a)} (start : ∀ a, s a ∈ Q a)
    (closed : ∀ a, ∀ q ∈ Q a, ∀ x ∈ (w a).toList, step a q x ∈ Q a) (hQ : PTime e Q) (hw : PTime e w)
    (hstep : PTime (ext e fun a => σ a × β) fun x => step x.1 x.2.1 x.2.2)
    (hout : PTime (ext e fun a => σ a × β) fun x => out x.1 x.2.1 x.2.2) (hs : PTime e s) :
    PTime e fun a => (w a).transduce (step a) (out a) (s a) :=
  (ptime_foldl_transduce start closed hQ hw hstep hout hs).snd

/-- Running an automaton whose states can be listed. -/
@[ptime] theorem ptime_foldl [∀ a, Finite (σ a)] (hσ : Listed e σ) (hw : PTime e w)
    (hstep : PTime (ext e fun a => σ a × β) fun x => step x.1 x.2.1 x.2.2) (hs : PTime e s) :
    PTime e fun a => (w a).foldl (step a) (s a) :=
  ptime_foldl_of_mem (Q := fun a => allOf (σ a)) (by simp) (by simp) hσ hw hstep hs

/-- Running a transducer whose states can be listed. -/
@[ptime] theorem ptime_transduce [∀ a, Finite (σ a)] (hσ : Listed e σ) (hw : PTime e w)
    (hstep : PTime (ext e fun a => σ a × β) fun x => step x.1 x.2.1 x.2.2)
    (hout : PTime (ext e fun a => σ a × β) fun x => out x.1 x.2.1 x.2.2) (hs : PTime e s) :
    PTime e fun a => (w a).transduce (step a) (out a) (s a) :=
  ptime_transduce_of_mem (Q := fun a => allOf (σ a)) (by simp) (by simp) hσ hw hstep hout hs

end Word

end MappingClasses
