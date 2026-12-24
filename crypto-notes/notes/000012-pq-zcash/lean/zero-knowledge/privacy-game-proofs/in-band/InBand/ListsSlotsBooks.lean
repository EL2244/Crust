import InBand.PrivacyGame
import PrunedLedger.PairedRelease
import Game.DeferredMatching
import PrunedLedger.PairedPlan
/-! Lists, slots and books: facts used on both sides -/
namespace PrivacyGame
def Thing.isOut {G} : Thing G → Bool | .out .. => true | _ => false
abbrev Pub.real {G} (D : Pub G) (ps : List (Nat × (Bool → Side G))) : Pub G := { D with pays := ps }
def lab {G} (x : Thing G) (e b : Nat) : Thing G × Nat := (x, if x.isOut then b else e + b)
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
section
variable (t : Bool)
def stop {α} : M α := fun _ => .ret t
def need (c : Bool) : M Unit := if c then pure () else stop t
def needAll {α} (f : α → M Bool) (l : List α) : M Unit := do need t ((← each f l).all id)
def got {α} (x : Option α) : M α := x.elim (stop t) pure
end
theorem each_map {α β γ} (f : β → M γ) (g : α → β) : ∀ l : List α, each f (l.map g) = each (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by simp only [List.map_cons, each, each_map f g l]
end PrivacyGame.Recursive
