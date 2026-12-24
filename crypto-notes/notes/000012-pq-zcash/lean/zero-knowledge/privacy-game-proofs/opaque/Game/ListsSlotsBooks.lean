import Game.RecursivePlay
import Game.DeferredMatching
import PrunedLedger.PairedPlan
/-! Lists, slots and books: facts used on both sides -/
namespace PrivacyGame
theorem mem_zi {α} {l : List α} {u p} (h : l[u]? = some p) : (p, u) ∈ l.zipIdx := List.mem_zipIdx_iff_getElem?.2 h
theorem get_app {α} {l l' : List α} {p : Nat} {x} (m : l[p]? = some x) : (l ++ l')[p]? = some x :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m
theorem getD_lt {α} {l : List α} {i d} (h : i < l.length) : l.getD i d = l[i] := by simp [List.getD, h]
instance {α β} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] : LawfulBEq (α ⊕ β) where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | exact congrArg _ (eq_of_beq h) | cases h
  rfl {a} := by rcases a with a | a <;> exact beq_self_eq_true a
section
variable {α β γ : Type} [BEq α] [LawfulBEq α]
theorem look_app {l l' : List (α × β)} {x y} (e : l.lookup x = some y) : (l ++ l').lookup x = some y := by
  simp [List.lookup_append, e]
theorem look_mem {l : List (α × β)} {x y} (e : l.lookup x = some y) : (x, y) ∈ l := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    by_cases c : x = a
    · subst c; simp at e; simp [e]
    · have : (x == a) = false := by simpa using c
      simp only [List.lookup, this] at e; exact .tail _ (ih e)
theorem look_none {l : List (α × β)} {x} : l.lookup x = none ↔ x ∉ l.map (·.1) := by
  simp only [List.lookup_eq_none_iff, List.mem_map, not_exists, not_and, bne_iff_ne]
  exact forall₂_congr fun _ _ => ne_comm
theorem look_some {l : List (α × β)} {x} (m : x ∈ l.map (·.1)) : ∃ y, l.lookup x = some y :=
  Option.ne_none_iff_exists'.1 fun e => look_none.1 e m
theorem look_new {l : List (α × β)} {x y} (e : l.lookup x = none) : (l ++ [(x, y)]).lookup x = some y := by
  simp [List.lookup_append, e]
theorem look_cases {l l' : List (α × β)} {x y} (e : (l ++ l').lookup x = some y) :
    l.lookup x = some y ∨ l.lookup x = none ∧ l'.lookup x = some y := by
  cases c : l.lookup x <;> simp_all [List.lookup_append]
theorem look_one {x y : α} {z w : β} (e : [(y, z)].lookup x = some w) : x = y ∧ w = z := by
  simpa using look_mem e
theorem look_map (f : β → γ) (x : α) : ∀ l : List (α × β), (l.map fun y => (y.1, f y.2)).lookup x = (l.lookup x).map f
  | [] => rfl
  | (a, b) :: l => by simp only [List.map_cons, List.lookup]; split; exacts [rfl, look_map f x l]
theorem look_idx {x y} : ∀ {l : List (α × β)}, l.lookup x = some y → l[(l.map (·.1)).idxOf x]? = some (x, y)
  | (a, b) :: l, e => by
    by_cases c : x = a
    · subst c; simp at e; simp [e]
    · have : (x == a) = false := by simpa using c
      simp only [List.lookup, this] at e; simpa [List.idxOf_cons, Ne.symm c] using look_idx e
theorem zip_look : ∀ {l : List α} {vs : List Nat} {a}, vs.length = l.length → a ∈ l →
    (a, ((l.zip vs).lookup a).getD 0) ∈ l.zip vs
  | b :: l, v :: vs, a, e, m => by
    by_cases c : a = b
    · simp [c]
    · have : (a == b) = false := by simpa using c
      simp only [List.zip_cons_cons, List.lookup, this]
      exact .tail _ (zip_look (by simpa using e) (by simpa [c] using m))
end
theorem f2_get {α β} {R : α → β → Prop} {l l'} (f : List.Forall₂ R l l') {i : Nat} :
    (∀ {x}, l[i]? = some x → ∃ y, l'[i]? = some y ∧ R x y) ∧ ∀ {y}, l'[i]? = some y → ∃ x, l[i]? = some x ∧ R x y := by
  induction f generalizing i with
  | nil => simp
  | cons a _ ih => cases i; simp [a]; simpa using ih
theorem map_getD (l : List Nat) : (List.range l.length).map (l.getD · 0) = l := by
  apply List.ext_getElem (by simp); intro i _ h; simp [List.getD, h]
theorem zi_aux {α β} (f : α → Bool) (g : α → Option β) (l : List α) :
    (l.zipIdx.filter (f ·.1)).filterMap (g ·.1) = (l.filter f).filterMap g := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.filter_map, List.filterMap_map]
  rfl
variable {G : Sig} {p : Side G}
theorem mem_outs {o} : o ∈ p.outs ↔ ∃ x, p.slots[o.1]? = some x ∧ Slot.out? (x, o.1) = some o := by
  simp only [Side.outs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, j⟩, m, e⟩
    obtain rfl : j = o.1 := by cases x <;> cases e <;> rfl
    exact ⟨x, List.mem_zipIdx_iff_getElem?.1 m, e⟩
  · exact fun ⟨x, a, e⟩ => ⟨_, mem_zi a, e⟩
/-- an output names its slot; it is open iff it is not sealed -/
theorem out_name {o u} (m : o ∈ p.outs) : p.name u o.1 = .out u o.1 ∧ (o.2.1 = true → p.opn o.1 = none) ∧
    (o.2.1 = false → ∃ a, o.2.2.1 = .inl a ∧ p.opn o.1 = some (a, o.2.2.2)) := by
  obtain ⟨x, a, e⟩ := mem_outs.1 m
  obtain ⟨j, o⟩ := o
  cases x <;> cases e <;> simp [Side.name, Side.opn, show p.slots[j]? = _ from a]
theorem rest_app {K K' : Book G} {f l} (e : K'.notes = K.notes ++ l)
    (h : ∀ x ∈ p.ins, (K.notes.lookup x).isSome) : p.rest K' f = p.rest K f := by
  simp only [Side.rest, e]; congr 5
  refine List.map_congr_left fun x m => ?_
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (h x m); rw [look_app g, g]
def Hd.Old (C : Pub G) : Hd → Prop | .given g => g < C.t | .rest u => u ∈ C.landed | .slot u _ => u ∈ C.landed
theorem mem_news {C : Pub G} {q x} (m : x ∈ C.news q) : x.1 ∈ (C.vers false q).map (·.u) ∧ C.pays.lookup x.1 = none ∧
    ∀ d, (C.pre d q).pays.lookup x.1 = some (x.2 d) := by
  simp only [Pub.news, List.mem_filterMap, List.mem_filter, List.mem_dedup, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, decide_eq_true_eq] at m
  obtain ⟨u, ⟨a, b⟩, p, c, p', d, rfl⟩ := m
  exact ⟨a, look_none.2 b, by rintro (_ | _); exacts [c, d]⟩
theorem news_nodup (C : Pub G) (q) : ((C.news q).map (·.1)).Nodup := by
  rw [List.Nodup, List.pairwise_map, Pub.news, List.pairwise_filterMap]
  refine ((List.nodup_dedup _).filter _).imp fun c x m y m' => ?_
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at m m'
  obtain ⟨_, -, _, -, rfl⟩ := m; obtain ⟨_, -, _, -, rfl⟩ := m'; exact c
end PrivacyGame

namespace PrivacyGame.Recursive
open PrunedLedger Hide
variable {U : Nat} {P : Params} {p : Side (sig U)}
local notation "G" => sig U
theorem sl_aux (l : List (Slot G × Nat)) : ((l.filterMap fun x => x.1.in?.map fun _ => x.2) ++
    (l.filterMap Slot.out?).map (·.1)).Perm (l.map (·.2)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases x with ⟨_ | _ | _, j⟩
    exacts [ih.cons j, List.perm_middle.trans (ih.cons j), List.perm_middle.trans (ih.cons j)]
theorem sl_perm (p : Side G) : (sl p).Perm (List.range p.slots.length) := by
  simpa [List.range_eq_range', sl, Side.outs] using sl_aux p.slots.zipIdx
theorem sl_nd (p : Side G) : (sl p).Nodup := (sl_perm p).nodup_iff.2 List.nodup_range
theorem ins_aux : ∀ (l : List (Slot G)) (k : Nat), List.Forall₂ (fun x j => k ≤ j ∧ l[j - k]? = some (.inp x))
    (l.filterMap Slot.in?) ((l.zipIdx k).filterMap fun x => x.1.in?.map fun _ => x.2)
  | [], _ => .nil
  | x :: l, k => by
    have := (ins_aux l (k + 1)).imp (S := fun y j => k ≤ j ∧ (x :: l)[j - k]? = some (.inp y)) fun y j a =>
      ⟨by omega, by rw [show j - k = j - (k + 1) + 1 by omega]; exact a.2⟩
    cases x
    exacts [.cons (by simp) this, this, this]
theorem sl_in {i : Nat} {x} (e : p.ins[i]? = some x) : p.slots[(sl p).getD i 0]? = some (.inp x) := by
  obtain ⟨j, a, -, b⟩ := (f2_get (ins_aux p.slots 0)).1 e
  simpa [sl, List.getD, get_app a] using b
theorem sl_out {i : Nat} {o} (e : p.outs[i]? = some o) : (sl p).getD (p.ins.length + i) 0 = o.1 := by
  simp [sl, List.getD, Side.ins, (ins_aux p.slots 0).length_eq, List.getElem?_append_right, e]
theorem sl_len (p : Side G) : p.ins.length + p.outs.length = p.slots.length := by
  simpa [sl, Side.ins, (ins_aux p.slots 0).length_eq] using (sl_perm p).length_eq
theorem outs_idx {i i' : Nat} {o o'} (e : p.outs[i]? = some o) (e' : p.outs[i']? = some o') (g : o.1 = o'.1) : i = i' := by
  have := (List.nodup_append.1 (sl_nd p)).2.1
  exact (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 e).1) this).1 (by simp [e, e', g])
theorem fullChain_flat (L : Chain) : (fullChain P L).flatten = L.flatten := by simp [fullChain]
theorem each_map {α β γ} (f : β → M γ) (g : α → β) : ∀ l : List α, each f (l.map g) = each (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by simp only [List.map_cons, each, each_map f g l]
theorem mem_keys {m} {κ : Key} : κ ∈ keysOf P m ↔ κ.Ok P m := by
  rcases κ with _ | ⟨_, _ | _⟩ | _ <;> simp [keysOf, Key.Ok]
theorem actAt_eq {E : Env U T} {e : Entry U T} {q : Nat} {z} (g : (e.ord E)[q]? = some z) : actAt E e q = z.2 := by
  simp [actAt, List.getD, g]
theorem word_form {y ℓ wd} {κ : Key} (o : κ.Ok P p.slots.length) : word (formOf P p y ℓ wd) κ = wd κ := by
  rcases κ with _ | ⟨_, _ | _⟩ | _ <;> simp_all [word, formOf, Key.Ok, Eff.a, List.getD]
theorem adrs_add (K : Book G) (t a w w') : adrs (K.add t a (.addr w)) w' = adrs K w' ++ if w = w' then [a] else [] := by
  simp only [adrs, Book.add, List.filter_append, List.map_append]; split <;> simp [*]
theorem adr_idx {K : Book G} {a w} (e : K.adr.lookup a = some w) : (adrs K w)[(adrs K w).idxOf a]? = some a :=
  List.getElem?_idxOf (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨look_mem e, by simp⟩, rfl⟩)
theorem f2_look {h : Hon U} {a} : ∀ l : List Hd, (∀ x ∈ l, ∃ y, h.notes.lookup x = some y ∧ y.a = a) →
    List.Forall₂ (fun x (y : Nat × Note T) => h.notes.lookup x = some ⟨a, y.1, y.2⟩) l
      (l.filterMap fun x => (h.notes.lookup x).map fun y => (y.k, y.N))
  | [], _ => .nil
  | x :: l, g => by
    obtain ⟨y, e, rfl⟩ := g x (.head _)
    simp only [List.filterMap_cons, e, Option.map_some]
    exact .cons e (f2_look l fun z m => g z (.tail _ m))
theorem mem_lands {C : Pub G} {a b x} (m : x ∈ lands C a b) :
    x.1 ∉ C.landed ∧ ∃ r ∈ a.ups, r.1.u = x.1 ∧ r.1.f = x.2 ∧ holds b r.2 := by
  simp only [lands, List.mem_filterMap, Option.map_eq_some_iff, List.mem_insertionSort, List.mem_filter,
    decide_eq_true_eq] at m
  obtain ⟨u, ⟨-, c⟩, r, e, rfl⟩ := m
  have := List.find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨c, r, List.mem_of_find?_eq_some e, this.1, rfl, this.2⟩
end PrivacyGame.Recursive
