import Shared.Complexity.PolyTime.Calculus.Types
import Shared.Complexity.PolyTime.Calculus.Parse
import Shared.Complexity.Definitions.Netlist

/-!
# Recognizing codes

A function in polynomial time is only ever run on a valid code. A witness, or a string that is claimed to be in a
language, comes with no such promise. `Recognized e β` says that the codes of `β` can be told from other trees, and
the tactic `ptime` proves it for the usual types.
-/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ ι κ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-- Whether a tree is the code of an element of `β a` can be decided in polynomial time. -/
def Recognized (e : α → Tree) (β : α → Type) [∀ a, Coded (β a)] : Prop :=
  PDec (ext e fun _ => Tree) fun p => ∃ b : β p.1, enc b = p.2

open Classical in
/-- The element with the code `t`, if there is one. -/
def ofCode (β : Type) [Coded β] (t : Tree) : Option β := if h : ∃ b : β, enc b = t then some h.choose else none

theorem ofCode_eq_some {β : Type} [Coded β] {t : Tree} {b : β} : ofCode β t = some b ↔ enc b = t := by
  unfold ofCode
  split
  · next h => exact ⟨fun k => Option.some.inj k ▸ h.choose_spec, fun k => congrArg _ (enc_injective (h.choose_spec.trans k.symm))⟩
  · next h => exact ⟨nofun, fun k => (h ⟨b, k⟩).elim⟩

@[simp] theorem ofCode_enc {β : Type} [Coded β] (b : β) : ofCode β (enc b) = some b := ofCode_eq_some.2 rfl

/-- The element whose code begins the string `s`, if there is one. -/
def ofPrefix (β : Type) [Coded β] (s : List Bool) : Option β := ofCode β (Tree.parse s).fst

@[simp] theorem ofPrefix_append {β : Type} [Coded β] (b : β) (s : List Bool) : ofPrefix β (encode b ++ s) = some b := by
  rw [ofPrefix, encode, Tree.parse_word_append]
  exact ofCode_enc b

@[simp] theorem ofPrefix_encode {β : Type} [Coded β] (b : β) : ofPrefix β (encode b) = some b := by
  simpa using ofPrefix_append b []

theorem Recognized.pull (h : Recognized e β) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Recognized e' fun a => β (φ a) :=
  PDec.pull h (fun p : Σ _ : α', Tree => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => Tree)

@[ptime] theorem PTime.ofCode {t : α → Tree} (h : Recognized e β) (ht : PTime e t) :
    PTime e fun a => ofCode (β a) (t a) := by
  have test : PDec e fun a => ∃ b : β a, Coded.enc b = t a := PDec.pull h (fun a => ⟨a, t a⟩) ht.ptree_ext
  exact @PTime.dite _ _ _ _ _ (fun _ => Classical.propDecidable _) _ _ test
    (PTime.some (PTree.congr ht.restrict fun p => p.2.choose_spec)) .none

@[ptime] theorem PTime.ofPrefix {s : α → List Bool} (h : Recognized e β) (hs : PTime e s) :
    PTime e fun a => ofPrefix (β a) (s a) := PTime.ofCode h (PTree.parse hs).fst

namespace Recognized

/-- A reader that is right on codes suffices, whatever it does on other trees. -/
theorem of_reader (d : ∀ a, Tree → Option (β a)) (hd : PTime (ext e fun _ => Tree) fun p => d p.1 p.2)
    (right : ∀ a b, d a (enc b) = some b) : Recognized e β := by
  have code : PTime (ext e fun _ => Tree) fun p => (d p.1 p.2).map enc :=
    hd.optionMap (f := fun _ => enc) (PTime.var (ι := fun p : Σ _ : α, Tree => β p.1))
  refine (PDec.eq code PTime.var.some).congr fun p => ⟨fun ⟨b, h⟩ => ?_, fun h => ?_⟩
  · simp [← h, right]
  · obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.1 h
    exact ⟨b, h⟩

private theorem left : PTime (ext e fun _ => Tree) fun p => p.2.fst := PTree.fst (PTime.var (ι := fun _ => Tree))
private theorem right : PTime (ext e fun _ => Tree) fun p => p.2.snd := PTree.snd (PTime.var (ι := fun _ => Tree))

private def spine : Tree → List Tree
  | .nil => []
  | .node l r => l :: spine r

private theorem spine_enc {β : Type} [Coded β] (l : List β) : spine (enc l) = l.map enc := by
  induction l with
  | nil => rfl
  | cons b l ih => exact congrArg _ ih

private theorem items : PTime (ext e fun _ => Tree) fun p => spine p.2 := by
  have same (t : Tree) : enc (spine t) = t := by
    induction t with
    | nil => rfl
    | node l r _ ih => exact congrArg (Tree.node l) ih
  exact PTree.congr (PTime.var (ι := fun _ => Tree)) fun p => same p.2

theorem of_listed [∀ a, Finite (ι a)] (h : Listed e ι) : Recognized e ι :=
  PDec.ex (ι := fun p : Σ _ : α, Tree => ι p.1) (p := fun p b => enc b = p.2) (h.pull _ ptree_ext)
    (PDec.eq (β := fun _ => Tree) (PTime.var (ι := fun p : Σ _ : α, Tree => ι p.1)) PTime.var.weaken)

@[ptime] theorem tree : Recognized e fun _ => Tree := of_reader (fun _ => some) (by ptime) fun _ _ => rfl
@[ptime] theorem bool : Recognized e fun _ => Bool := of_listed (.const _)
@[ptime] theorem unit : Recognized e fun _ => PUnit := of_listed (.const _)
@[ptime] theorem fin {n : α → ℕ} (hn : PTime e n) : Recognized e fun a => Fin (n a) := of_listed (.fin hn)
@[ptime] theorem zmod {n : α → ℕ} [∀ a, NeZero (n a)] (hn : PTime e n) : Recognized e fun a => ZMod (n a) :=
  of_listed (.zmod hn)

@[ptime] theorem nat : Recognized e fun _ => ℕ :=
  of_reader (fun _ t => some (spine t).length) items.length.some fun _ n => congrArg some <| by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + 1) ih

@[ptime] theorem list (h : Recognized e β) : Recognized e fun a => List (β a) :=
  have := items (e := e)
  of_reader (fun a t => some ((spine t).filterMap fun x => ofCode (β a) x)) (by ptime) fun a l => by
    simp [spine_enc, List.filterMap_map, Function.comp_def]

@[ptime] theorem sigma {δ : ∀ a, β a → Type} [∀ a b, Coded (δ a b)] (h : Recognized e β)
    (h' : Recognized (ext e β) fun p => δ p.1 p.2) : Recognized e fun a => Σ b, δ a b := by
  have := left (e := e)
  have := right (e := e)
  have : Recognized (ext (ext e fun _ => Tree) fun p => β p.1) fun p => δ p.1.1 p.2 :=
    h'.pull (fun p : Σ p : Σ _ : α, Tree, β p.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map β)
  refine of_reader (fun a t => (ofCode (β a) t.fst).bind fun b => (ofCode (δ a b) t.snd).map fun x => ⟨b, x⟩)
    (by ptime) fun a ⟨b, x⟩ => ?_
  change (ofCode _ (enc b)).bind (fun b' => (ofCode (δ a b') (enc x)).map fun x => (⟨b', x⟩ : Σ b, δ a b)) = _
  simp

/-- A type that has the same codes as a recognized one, such as a structure that is coded as the tuple of its fields. -/
theorem of_codes (h : Recognized e β) (φ : ∀ a, γ a → β a) (same : ∀ a x, enc x = enc (φ a x))
    (onto : ∀ a, Function.Surjective (φ a)) : Recognized e γ :=
  PDec.congr h fun p => by simp only [same, (onto p.1).exists]

@[ptime] theorem prod (h : Recognized e β) (h' : Recognized e γ) : Recognized e fun a => β a × γ a :=
  (h.sigma (δ := fun a _ => γ a) (h'.pull _ ptree_ext)).of_codes (fun _ p => ⟨p.1, p.2⟩) (fun _ _ => rfl)
    fun _ p => ⟨(p.1, p.2), rfl⟩

@[ptime] theorem option (h : Recognized e β) : Recognized e fun a => Option (β a) := by
  have := left (e := e)
  refine of_reader (fun a t => some (if t = .nil then none else ofCode (β a) t.fst)) (by ptime) fun a o => ?_
  cases o with
  | none => rfl
  | some b => exact congrArg some ((ite_eq_right Tree.noConfusion).trans (ofCode_enc b))

@[ptime] theorem sum (h : Recognized e β) (h' : Recognized e γ) : Recognized e fun a => β a ⊕ γ a := by
  have := left (e := e)
  have := right (e := e)
  refine of_reader (fun a t => if t.fst = .nil then (ofCode (β a) t.snd).map fun b => .inl b
    else (ofCode (γ a) t.snd).map fun c => .inr c) (by ptime) fun a s => ?_
  cases s with
  | inl b => exact (ite_eq_left rfl).trans (congrArg (Option.map _) (ofCode_enc b))
  | inr c => exact (ite_eq_right Tree.noConfusion).trans (congrArg (Option.map _) (ofCode_enc c))

@[ptime] theorem subtype {q : ∀ a, β a → Prop} (h : Recognized e β) (hq : PDec (ext e β) fun p => q p.1 p.2) :
    Recognized e fun a => Subtype (q a) := by
  classical
  exact of_reader (fun a t => (ofCode (β a) t).bind fun b => if h : q a b then some ⟨b, h⟩ else none) (by ptime)
    fun a b => (congrArg (Option.bind · _) (ofCode_enc b.1)).trans (dite_eq_left b.2)

@[ptime] theorem finset (h : Recognized e β) : Recognized e fun a => Finset (β a) := by
  classical
  exact of_reader (fun a t => (ofCode (List (β a)) t).map fun l => l.toFinset) (by ptime)
    fun a s => (congrArg (Option.map _) (ofCode_enc (sorted s))).trans (by simp)

@[ptime] theorem pi [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] (h : Listed e ι)
    (h' : Recognized (ext e ι) fun p => δ p.1 p.2) : Recognized e fun a => ∀ i, δ a i := by
  classical
  let entry (a : α) (t : Tree) (i : ι a) := ofCode (δ a i) ((spine t).getD ((allOf (ι a)).idxOf i) .nil).snd
  have computed : PTime (ext (ext e fun _ => Tree) fun p => ι p.1) fun p => entry p.1.1 p.1.2 p.2 := by
    have := items (e := e)
    have item : PTime (ext (ext e fun _ => Tree) fun p => ι p.1) fun p =>
      (spine p.1.2).getD ((allOf (ι p.1.1)).idxOf p.2) .nil := by ptime
    exact PTime.ofCode (h'.pull (fun p : Σ p : Σ _ : α, Tree, ι p.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map ι))
      (PTree.snd item)
  have right (a : α) (f : ∀ i, δ a i) (i : ι a) : entry a (enc f) i = some (f i) := by
    have table : spine (enc f) = _ := spine_enc ((allOf (ι a)).map fun i => (⟨i, f i⟩ : Σ i, δ a i))
    have lt := List.idxOf_lt_length_iff.2 (mem_allOf i)
    simp only [entry, table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
      List.getElem_idxOf lt]
    exact ofCode_enc (f i)
  clear_value entry
  refine of_reader (fun a t => if h : ∀ i, entry a t i ≠ none then
    some fun i => (entry a t i).get (Option.isSome_iff_ne_none.2 (h i)) else none) ?_ fun a f => by simp [right]
  refine PTime.dite (by ptime) (PTime.some (PTime.lam (by ptime) (PTime.of_some ?_))) .none
  simp only [Option.some_get]
  ptime

@[ptime] theorem matrix [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (hι : Listed e ι) (hκ : Listed e κ)
    (h : Recognized e β) : Recognized e fun a => Matrix (ι a) (κ a) (β a) :=
  show Recognized e fun a => ι a → κ a → β a by ptime

@[ptime] theorem equiv [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (hι : Listed e ι) (hκ : Listed e κ) :
    Recognized e fun a => ι a ≃ κ a :=
  have := of_listed hκ
  of_codes (β := fun a => {f : ι a → κ a // (∀ i j, f i = f j → i = j) ∧ ∀ k, ∃ i, f i = k}) (by ptime)
    (fun _ σ => ⟨σ, fun _ _ h => σ.injective h, σ.surjective⟩) (fun _ _ => rfl)
    fun _ f => ⟨Equiv.ofBijective f.1 ⟨fun i j => f.2.1 i j, f.2.2⟩, rfl⟩

@[ptime] theorem gates [∀ a, Finite (κ a)] {s : α → ℕ} (hι : Recognized e ι) (hκ : Listed e κ) (hs : PTime e s) :
    Recognized e fun a => Gates (ι a) (κ a) (s a) :=
  of_codes (φ := fun _ C => (C.op, C.left, C.right, C.out)) (by ptime) (fun _ _ => rfl)
    fun _ p => ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, rfl⟩

end Recognized

end Complexity
