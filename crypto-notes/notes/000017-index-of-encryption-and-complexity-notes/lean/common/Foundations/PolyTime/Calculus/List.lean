import Foundations.PolyTime.Calculus.Nat

/-! Polynomial-time rules for lists, for sorting by code, and for loops that keep a list as their state. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ ι κ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
variable {l l' : ∀ a, List (β a)} {n : α → ℕ}

/-- Mapping a code-preserving function over a list does not change the code of the list. -/
theorem enc_map_of_enc_eq {β γ : Type} [Coded β] [Coded γ] {f : β → γ} (h : ∀ b, enc (f b) = enc b) (l : List β) :
    enc (l.map f) = enc l := congrArg Tree.ofList (List.map_map.trans (List.map_congr_left fun b _ => h b))
theorem size_enc_of_perm {β : Type} [Coded β] {l l' : List β} (h : l.Perm l') : (enc l).size = (enc l').size := by
  rw [size_enc_list, size_enc_list, (h.map _).sum_eq]
/-- A list whose codes strictly increase equals the sorted list of the set of its members. -/
theorem sorted_eq {β : Type} [Coded β] {s : Finset β} {l : List β} (h : l.Pairwise fun x y => enc x < enc y)
    (mem : ∀ x, x ∈ l ↔ x ∈ s) : sorted s = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => enc_injective (le_antisymm h h')) (pairwise_sorted s)
    (h.imp le_of_lt) ((List.perm_ext_iff_of_nodup (nodup_sorted s) (h.imp fun h eq => h.ne (congrArg enc eq))).2
      fun x => by rw [mem_sorted, mem])
theorem pairwise_lt_sorted {β : Type} [Coded β] (s : Finset β) : (sorted s).Pairwise fun x y => enc x < enc y :=
  ((pairwise_sorted s).and (nodup_sorted s)).imp fun h => lt_of_le_of_ne h.1 (enc_injective.ne h.2)
/-- A single step of insertion sort. -/
theorem sorted_insert {β : Type} [Coded β] [DecidableEq β] (x : β) (s : Finset β) : sorted (insert x s) =
    ((sorted s).filter fun z => ¬enc x ≤ enc z) ++ x :: (sorted s).filter fun z => ¬enc z ≤ enc x := by
  refine sorted_eq ?_ fun z => ?_
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_filter, List.mem_cons, decide_eq_true_eq, not_le]
    refine ⟨(pairwise_lt_sorted s).filter _, ⟨fun _ h => h.2, (pairwise_lt_sorted s).filter _⟩, ?_⟩
    rintro y ⟨-, hy⟩ z (rfl | ⟨-, hz⟩)
    exacts [hy, hy.trans hz]
  · simp only [List.mem_append, List.mem_cons, List.mem_filter, mem_sorted, decide_eq_true_eq, not_le,
      Finset.mem_insert]
    rcases lt_trichotomy (enc z) (enc x) with h | h | h
    · tauto
    · simp [enc_injective h]
    · tauto

@[ptime] theorem PTime.attach (hl : PTime e l) : PTime e fun a => (l a).attach :=
  PTree.congr hl fun a => by rw [← enc_map_of_enc_eq (f := Subtype.val) fun _ => rfl, List.attach_map_subtype_val]
@[ptime] theorem PTime.append (hl : PTime e l) (hl' : PTime e l') : PTime e fun a => l a ++ l' a := by
  refine .listRec (σ := fun a s => s ++ l' a) (f := fun _ x y => x :: y) (fun _ _ _ => rfl) hl hl' (by ptime)
    (hl.size.add hl'.size) fun a s hs => ?_
  have := size_enc_append s (l' a)
  have := size_enc_le_of_sublist hs.sublist
  omega
@[ptime] theorem PTime.map {f : ∀ a, β a → γ a} (hl : PTime e l) (hf : PTime (ext e β) fun p => f p.1 p.2) :
    PTime e fun a => (l a).map (f a) := by
  obtain ⟨b, hb, le⟩ := PBound.uniform (m := fun a x => (enc (f a x)).size) hf.size hl.size
  refine .listRec (σ := fun a s => s.map (f a)) (f := fun a x y => f a x :: y) (fun _ _ _ => rfl) hl .nil
    (by ptime [hf.substAlong, PTree.self]) ((hl.length.pbound.mul (hb.add (.const 1))).add (.const 1))
    fun a s hs => (size_enc_le_of_sublist (hs.sublist.map _)).trans ?_
  simpa using size_enc_list_le (l := (l a).map (f a)) (k := b a)
    (List.forall_mem_map.2 fun x hx => le a x (size_enc_le_of_mem hx))

/-- It suffices that the function is computable on the entries of the list. -/
theorem PTime.map_of_mem {f : ∀ a, β a → γ a} (hl : PTime e l)
    (hf : PTime (sub (ext e β) fun p => p.2 ∈ l p.1) fun p => f p.1.1 p.1.2) : PTime e fun a => (l a).map (f a) :=
  (PTime.map (l := fun a => (l a).attach) (f := fun a x => f a x.1) hl.attach
    (hf.pull (fun p : Σ a, {x // x ∈ l a} => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) .self)).congr fun _ => by simp
@[ptime] theorem PTime.flatten {l : ∀ a, List (List (β a))} (hl : PTime e l) : PTime e fun a => (l a).flatten := by
  refine .listRec (σ := fun _ s => s.flatten) (f := fun _ x y => x ++ y) (fun _ _ _ => rfl) hl .nil (by ptime)
    hl.size fun a s hs => le_trans ?_ (size_enc_le_of_sublist hs.sublist)
  clear hs
  induction s with
  | nil => rfl
  | cons x s ih =>
    have := size_enc_append x s.flatten
    rw [List.flatten_cons, size_enc_cons]
    omega
@[ptime] theorem PTime.flatMap {f : ∀ a, β a → List (γ a)} (hl : PTime e l)
    (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => (l a).flatMap (f a) := (hl.map hf).flatten
/-- It suffices that the function is computable on the entries of the list. -/
theorem PTime.flatMap_of_mem {f : ∀ a, β a → List (γ a)} (hl : PTime e l)
    (hf : PTime (sub (ext e β) fun p => p.2 ∈ l p.1) fun p => f p.1.1 p.1.2) : PTime e fun a => (l a).flatMap (f a) :=
  (hl.map_of_mem hf).flatten
/-- The concatenation of computable lists over a fixed list of indices is computable. -/
theorem PTime.flatMap_const {I : Type} {l : List I} {f : I → ∀ a, List (γ a)} (hf : ∀ i ∈ l, PTime e (f i)) :
    PTime e fun a => l.flatMap fun i => f i a := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact (hf i List.mem_cons_self).append (ih fun j hj => hf j (List.mem_cons_of_mem _ hj))
@[ptime] theorem PTime.filterMap {f : ∀ a, β a → Option (γ a)} (hl : PTime e l)
    (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => (l a).filterMap (f a) := by
  have h : PTime e fun a => (l a).flatMap fun x => (f a x).elim [] fun y => [y] := by ptime
  refine h.congr fun a => ?_
  rw [List.filterMap_eq_flatMap_toList]
  exact List.flatMap_congr fun x _ => by cases f a x <;> rfl
@[ptime] theorem PTime.filter {p : ∀ a, β a → Bool} (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).filter (p a) := by
  have h : PTime e fun a => (l a).filterMap fun x => if p a x = true then .some x else .none := by ptime
  exact h.congr fun _ => (congrFun List.filterMap_eq_filter _).symm
@[ptime] theorem PTime.find? {p : ∀ a, β a → Bool} (hl : PTime e l) (hp : PTime (ext e β) fun x => p x.1 x.2) :
    PTime e fun a => (l a).find? (p a) := (hl.filter hp).head?.congr fun _ => List.head?_filter.symm
@[ptime] theorem PTime.drop (hn : PTime e n) (hl : PTime e l) : PTime e fun a => (l a).drop (n a) :=
  .recurrence_of_small (σ := fun a i => (l a).drop i) (f := fun _ _ s => s.tail) (fun _ _ _ => List.tail_drop.symm)
    hn hl (by ptime) hl.size fun _ _ _ => size_enc_le_of_sublist (List.drop_sublist ..)
@[ptime] theorem PTime.getElem? (hl : PTime e l) (hn : PTime e n) : PTime e fun a => (l a)[n a]? :=
  (hn.drop hl).head?.congr fun _ => List.head?_drop.symm
@[ptime] theorem PTime.take (hn : PTime e n) (hl : PTime e l) : PTime e fun a => (l a).take (n a) :=
  ((hl.length.subNat hn).drop hl.reverse).reverse.congr fun _ => by rw [← List.reverse_take, List.reverse_reverse]
@[ptime] theorem PTime.getElem {h : ∀ a, n a < (l a).length} (hl : PTime e l) (hn : PTime e n) :
    PTime e fun a => (l a)[n a]'(h a) :=
  (PTree.fst (hl.getElem? hn)).congr fun a => by dsimp only; rw [List.getElem?_eq_getElem (h a)]; rfl
@[ptime] theorem PTime.getD {d : ∀ a, β a} (hl : PTime e l) (hn : PTime e n) (hd : PTime e d) :
    PTime e fun a => (l a).getD (n a) (d a) := (hl.getElem? hn).optionGetD hd
@[ptime] theorem PTime.range (hn : PTime e n) : PTime e fun a => List.range (n a) := by
  refine .recurrence_of_small (σ := fun _ i => List.range i) (f := fun _ i s => s ++ [i])
    (fun _ _ _ => List.range_succ) hn .nil (by ptime) ((hn.pbound.mul (hn.size.add (.const 1))).add (.const 1))
    fun a i hi => (size_enc_le_of_sublist (List.range_sublist.2 hi)).trans ?_
  simpa using size_enc_list_le (l := List.range (n a)) (k := (enc (n a)).size) fun j hj => by
    have := List.mem_range.1 hj
    simp only [size_enc_nat]
    omega
@[ptime] theorem PTime.finRange (hn : PTime e n) : PTime e fun a => List.finRange (n a) :=
  PTree.congr hn.range fun _ =>
    (enc_map_of_enc_eq (f := Fin.val) (fun _ => rfl) _).symm.trans (congrArg enc List.map_coe_finRange_eq_range)
@[ptime] theorem PTime.replicate {x : ∀ a, β a} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => List.replicate (n a) (x a) :=
  (hn.range.map (f := fun a _ => x a) hx.weaken).congr fun _ => by simp
@[ptime] theorem PTime.ofFn {f : ∀ a, Fin (n a) → β a} (hn : PTime e n)
    (hf : PTime (ext e fun a => Fin (n a)) fun p => f p.1 p.2) : PTime e fun a => List.ofFn (f a) :=
  (hn.finRange.map hf).congr fun _ => List.ofFn_eq_map
@[ptime] theorem PTime.zip {m : ∀ a, List (γ a)} (hl : PTime e l) (hm : PTime e m) :
    PTime e fun a => (l a).zip (m a) := by
  have h : PTime e fun a => List.ofFn fun i : Fin (min (l a).length (m a).length) =>
      ((l a)[i.1]'(lt_min_iff.1 i.2).1, (m a)[i.1]'(lt_min_iff.1 i.2).2) := by ptime
  exact h.congr fun _ => List.ext_getElem (by simp) (by simp)
@[ptime] theorem PTime.listSumNat {l : α → List ℕ} (hl : PTime e l) : PTime e fun a => (l a).sum :=
  (hl.flatMap (f := fun _ => List.range) PTime.var.range).length.congr fun _ => by simp
@[ptime] theorem PDec.ballList {p : ∀ a, β a → Prop} (hl : PTime e l) (hp : PDec (ext e β) fun x => p x.1 x.2) :
    PDec e fun a => ∀ b ∈ l a, p a b := by
  classical
  have h : PDec e fun a => (l a).filter (fun b => decide ¬p a b) = [] := by ptime
  exact h.congr fun _ => by simp
@[ptime] theorem PDec.bexList {p : ∀ a, β a → Prop} (hl : PTime e l) (hp : PDec (ext e β) fun x => p x.1 x.2) :
    PDec e fun a => ∃ b ∈ l a, p a b :=
  (PDec.ballList (p := fun a b => ¬p a b) hl hp.not).not.congr fun _ => by simp
@[ptime] theorem PDec.memList {x : ∀ a, β a} (hx : PTime e x) (hl : PTime e l) : PDec e fun a => x a ∈ l a :=
  (PDec.bexList (p := fun a b => b = x a) hl (.eq .var hx.weaken)).congr fun _ => by simp
@[ptime] theorem PTime.idxOf [∀ a, DecidableEq (β a)] {x : ∀ a, β a} (hx : PTime e x) (hl : PTime e l) :
    PTime e fun a => (l a).idxOf (x a) := by
  have h : PDec (ext e fun _ => ℕ) fun p => (l p.1).length ≤ p.2 ∨ x p.1 ∈ (l p.1).take (p.2 + 1) := by ptime
  refine .of_pdec_le (h.congr fun p => ?_) (hl.length.pbound.of_le fun _ => List.idxOf_le_length)
  by_cases mem : x p.1 ∈ l p.1
  · have := List.idxOf_lt_length_of_mem mem
    rw [List.mem_take_iff_idxOf_lt mem]
    omega
  · simp [List.idxOf_eq_length mem, mt List.mem_of_mem_take mem]
/-- The set of entries of a list is computable: sort and discard repetitions. -/
@[ptime] theorem PTime.toFinset [∀ a, DecidableEq (β a)] (hl : PTime e l) : PTime e fun a => (l a).toFinset := by
  refine PTime.listRec (σ := fun _ s => Unif.sorted s.toFinset)
    (f := fun _ x y => (y.filter fun z => ¬enc x ≤ enc z) ++ x :: y.filter fun z => ¬enc z ≤ enc x)
    (fun _ _ _ => by rw [List.toFinset_cons, sorted_insert]) hl (PTime.nil.congr fun _ => List.eq_nil_iff_forall_not_mem.2 (by simp))
    (by ptime [PDec.enc_le]) hl.size fun a s hs => ?_
  obtain ⟨t, perm, sub⟩ := List.subperm_of_subset (l₂ := l a) (nodup_sorted s.toFinset) fun x hx =>
    hs.subset (by simpa using hx)
  exact (size_enc_of_perm perm).ge.trans (size_enc_le_of_sublist sub)

/-! ## Loops with a list as state -/

/-- Course-of-values recursion in a bounded type: each term is computed from the list of those before it. -/
theorem PTime.courseOfValues {σ : ∀ a, ℕ → β a} {f : ∀ a, ℕ → List (β a) → β a} (hβ : Bounded e β)
    (h : ∀ a i, σ a i = f a i ((List.range i).map (σ a))) (hn : PTime e n)
    (hf : PTime (ext (ext e fun _ => ℕ) fun p => List (β p.1)) fun p => f p.1.1 p.1.2 p.2) :
    PTime e fun a => σ a (n a) := by
  obtain ⟨b, hb, le⟩ := hβ.list hn.pbound
  have earlier : PTime e fun a => (List.range (n a)).map (σ a) :=
    .recurrence_of_small (σ := fun a i => (List.range i).map (σ a)) (f := fun a i l => l ++ [f a i l])
      (fun a i _ => by simp [List.range_succ, ← h]) hn .nil (by ptime) hb fun a i hi => le a ⟨_, by simpa⟩
  exact (hf.pull (fun a => ⟨⟨a, n a⟩, _⟩) (hn.ptree_ext.node earlier)).congr fun a => h a _

/-- A branching process whose states are few and all good, where good states have small codes and the step
is computable on good states. -/
theorem PTime.iterate_flatMap {step : ∀ a, β a → List (β a)} {good : ∀ a, β a → Prop} {x : ∀ a, β a} {b : α → ℕ}
    (hn : PTime e n) (hx : PTime e x)
    (hstep : PTime (sub (ext e β) fun p => good p.1 p.2) fun p => step p.1.1 p.1.2)
    (small : PSize (fun p : {p : Σ a, β a // good p.1 p.2} => e p.1.1) fun p => p.1.2) (hb : PBound e b)
    (inv : ∀ a i, ((fun l => l.flatMap (step a))^[i] [x a]).length ≤ b a ∧
      ∀ c ∈ (fun l => l.flatMap (step a))^[i] [x a], good a c) :
    PTime e fun a => (fun l => l.flatMap (step a))^[n a] [x a] := by
  let σ (a : α) (i : ℕ) : List (β a) := (fun l => l.flatMap (step a))^[i] [x a]
  obtain ⟨c, hc⟩ : PSize (fun p : α × ℕ => e p.1) fun p => σ p.1 p.2 :=
    .list ((hb.pull _ .self).of_le fun p => (inv p.1 p.2).1)
      small⟪fun p => ⟨⟨p.1.1, p.2.1⟩, (inv p.1.1 p.1.2).2 _ p.2.2⟩⟫
  refine PTime.trajectory (σ := σ) hn (hx.cons .nil) ((PBound.size.add (.const 1)).pow c) (fun a i _ => hc (a, i)) ?_
  refine PTime.congr (.flatMap_of_mem (l := fun p : Σ a, Fin (n a) => σ p.1 p.2) (f := fun p => step p.1) ?_ ?_)
    fun p => Function.iterate_succ_apply' ..
  · exact PTree.self.snd
  · exact hstep.pull (fun p : {p : Σ p : Σ a, Fin (n a), β p.1 // p.2 ∈ σ p.1.1 p.1.2} =>
      ⟨⟨p.1.1.1, p.1.2⟩, (inv _ _).2 _ p.2⟩) (PTree.self.fst.fst.fst.node PTree.self.snd)

end Pke.Unif
