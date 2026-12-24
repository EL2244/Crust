import Shared.Complexity.PolyTime.Calculus.Coded
import Shared.Complexity.PolyTime.Calculus.Attr

/-! The rules that concern contexts, branching, propositional logic and the basic type formers. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ ι κ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-! ## Rules for contexts -/

theorem PTime.congr {f g : ∀ a, β a} (h : PTime e f) (eq : ∀ a, g a = f a) : PTime e g := (funext eq : g = f) ▸ h
theorem PDec.congr {p q : α → Prop} (h : PDec e p) (eq : ∀ a, q a ↔ p a) : PDec e q :=
  (funext fun a => propext (eq a) : q = p) ▸ h
theorem PTime.const {β : Type} [Coded β] (b : β) : PTime e fun _ => b := PTree.const _
theorem PTime.of_isEmpty [IsEmpty α] {f : ∀ a, β a} : PTime e f := PTree.self.congr isEmptyElim
theorem PDec.const (p : Prop) : PDec e fun _ => p := PTree.const _
theorem Listed.const (β : Type) [Coded β] [Finite β] : Listed e fun _ => β := PTree.const _
theorem Bounded.const (β : Type) [Coded β] [Finite β] : Bounded e fun _ => β :=
  let ⟨b, hb⟩ := Tree.exists_size_le (enc : β → Tree)
  ⟨fun _ => b, .const b, fun _ => hb⟩
/-- Parameters that form a coded type are themselves computed values. -/
@[ptime] theorem PTime.self {α : Type} [Coded α] : PTime (enc : α → Tree) fun a => a := PTree.self
@[ptime] theorem PTime.var : PTime (ext e ι) fun p => p.2 := (PTree.self (e := ext e ι)).snd
theorem PTime.size {f : ∀ a, β a} (h : PTime e f) : PSize e f := PTree.size h
theorem Bounded.psize (h : Bounded e β) (f : ∀ a, β a) : PSize e f :=
  let ⟨_, hb, le⟩ := h
  hb.of_le fun a => le a _
theorem Bounded.of_psize (h : PSize (fun p : Σ a, β a => e p.1) fun p => p.2) : Bounded e β :=
  let ⟨c, hc⟩ := h
  ⟨_, (PBound.size.add (.const 1)).pow c, fun a x => hc ⟨a, x⟩⟩

theorem ptree_ext : PTree (ext e ι) fun p => e p.1 := (PTree.self (e := ext e ι)).fst
theorem ptree_sub {c : α → Prop} : PTree (sub e c) fun p => e p.1 := PTree.self

/-- Interchanging a condition on the parameters and a later variable. -/
theorem ptree_sub_ext {c : α → Prop} :
    PTree (sub (ext e β) fun p => c p.1) fun p => ext (sub e c) (fun a => β a.1) ⟨⟨p.1.1, p.2⟩, p.1.2⟩ := PTree.self
/-- Swapping two variables. -/
theorem ptree_ext_swap :
    PTree (ext (ext e β) fun p => γ p.1) fun p => .node (.node (e p.1.1) (enc p.2)) (enc p.1.2) :=
  (PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd
/-- The variable is instantiated by a computed value. -/
theorem PTime.ptree_ext {i : ∀ a, ι a} (h : PTime e i) : PTree e fun a => ext e ι ⟨a, i a⟩ := PTree.self.node h
/-- Extension of a map of parameters by one variable. -/
theorem PTree.ext_map {φ : α' → α} (hφ : PTree e' fun a => e (φ a)) (ι : α → Type) [∀ a, Coded (ι a)] :
    PTree (ext e' fun a => ι (φ a)) fun p => ext e ι ⟨φ p.1, p.2⟩ := (hφ.pull Sigma.fst ptree_ext).node PTime.var

theorem PTime.pull {f : ∀ a, β a} (h : PTime e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PTime e' fun a => f (φ a) := PTree.pull h φ hφ
theorem PDec.pull {p : α → Prop} (h : PDec e p) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PDec e' fun a => p (φ a) := PTree.pull h φ hφ
theorem Listed.pull [∀ a, Finite (ι a)] (h : Listed e ι) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Listed e' fun a => ι (φ a) := PTree.pull h φ hφ
theorem Bounded.pull (h : Bounded e β) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Bounded e' fun a => β (φ a) :=
  let ⟨_, hb, le⟩ := h
  ⟨_, hb.pull φ hφ, fun a => le (φ a)⟩

/-- Weakening: an additional variable or condition may be left unused. -/
theorem PTime.weaken {f : ∀ a, β a} (h : PTime e f) : PTime (ext e ι) fun p => f p.1 := h.pull _ Complexity.ptree_ext
theorem PDec.weaken {c : α → Prop} (h : PDec e c) : PDec (ext e ι) fun p => c p.1 := h.pull _ ptree_ext
theorem PTime.restrict {f : ∀ a, β a} {c : α → Prop} (h : PTime e f) : PTime (sub e c) fun p => f p.1 :=
  h.pull _ ptree_sub

/-- A computed value is substituted for the last variable. -/
theorem PTime.subst {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] {f : ∀ a i, δ a i} {i : ∀ a, ι a}
    (h : PTime (ext e ι) fun p => f p.1 p.2) (hi : PTime e i) : PTime e fun a => f a (i a) :=
  h.pull (fun a => ⟨a, i a⟩) hi.ptree_ext
/-- A computed value is substituted for the last variable, along a map of parameters. -/
theorem PTime.substAlong {f : ∀ a, ι a → β a} (h : PTime (ext e ι) fun p => f p.1 p.2) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) {i : ∀ a, ι (φ a)} (hi : PTime e' i) : PTime e' fun a => f (φ a) (i a) :=
  h.pull (fun a => ⟨φ a, i a⟩) (hφ.node hi)
theorem PDec.substAlong {p : ∀ a, ι a → Prop} (h : PDec (ext e ι) fun x => p x.1 x.2) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) {i : ∀ a, ι (φ a)} (hi : PTime e' i) : PDec e' fun a => p (φ a) (i a) :=
  h.pull (fun a => ⟨φ a, i a⟩) (hφ.node hi)

/-! ## Rules for branching and logic -/

theorem enc_bool_eq_nil {b : Bool} : enc b = .nil ↔ b = false := enc_injective.eq_iff' (b := false) rfl

/-- Case distinction on a decided predicate. Computability of a branch is required only where it is taken. -/
theorem PDec.branch {c : α → Prop} {g : α → Tree} (hc : PDec e c) (yes : PTree (sub e c) fun p => g p.1)
    (no : PTree (sub e fun a => ¬c a) fun p => g p.1) : PTree e g :=
  PTree.dite hc (yes.pull (fun a : {_a // _} => ⟨a.1, by simpa [enc_bool_eq_nil] using a.2⟩) .self)
    (no.pull (fun a : {_a // _} => ⟨a.1, by simpa [enc_bool_eq_nil] using a.2⟩) .self)

@[ptime] theorem PTime.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → β a} {g : ∀ a, ¬c a → β a}
    (hc : PDec e c) (hf : PTime (sub e c) fun p => f p.1 p.2) (hg : PTime (sub e fun a => ¬c a) fun p => g p.1 p.2) :
    PTime e fun a => if h : c a then f a h else g a h :=
  hc.branch (PTree.congr hf fun p => congrArg enc (dite_eq_left p.2))
    (PTree.congr hg fun p => congrArg enc (dite_eq_right p.2))
@[ptime] theorem PTime.ite {c : α → Prop} [∀ a, Decidable (c a)] {f g : ∀ a, β a} (hc : PDec e c) (hf : PTime e f)
    (hg : PTime e g) : PTime e fun a => if c a then f a else g a := PTime.dite hc hf.restrict hg.restrict
@[ptime] theorem PTime.decide {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) : PTime e fun a => decide (c a) :=
  PTime.congr hc fun _ => decide_eq_decide.2 .rfl
@[ptime] theorem PTime.cond {c : α → Bool} {f g : ∀ a, β a} (hc : PTime e c) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => cond (c a) (f a) (g a) :=
  (PTree.cond hc hf hg).congr fun a => by dsimp only; cases c a <;> rfl
@[ptime] theorem PDec.eq {f g : ∀ a, β a} (hf : PTime e f) (hg : PTime e g) : PDec e fun a => f a = g a :=
  (PTree.eq hf hg).congr fun _ => congrArg Tree.ofBool (decide_eq_decide.2 enc_injective.eq_iff.symm)
theorem PDec.enc_le {f g : ∀ a, β a} (hf : PTime e f) (hg : PTime e g) : PDec e fun a => enc (f a) ≤ enc (g a) :=
  (PTree.le hf hg).congr fun _ => congrArg Tree.ofBool (decide_eq_decide.2 .rfl)

section
variable {p q r : α → Prop}
@[ptime] theorem PDec.ite [∀ a, Decidable (r a)] (hr : PDec e r) (hp : PDec e p) (hq : PDec e q) :
    PDec e fun a => if r a then p a else q a :=
  (PTime.ite hr hp hq).congr fun a => by by_cases h : r a <;> simp [h]
@[ptime] theorem PDec.not (hp : PDec e p) : PDec e fun a => ¬p a := by
  classical exact (hp.ite (.const False) (.const True)).congr fun _ => by simp
@[ptime] theorem PDec.and (hp : PDec e p) (hq : PDec e q) : PDec e fun a => p a ∧ q a := by
  classical exact (hp.ite hq (.const False)).congr fun _ => by simp
@[ptime] theorem PDec.or (hp : PDec e p) (hq : PDec e q) : PDec e fun a => p a ∨ q a := by
  classical exact (hp.ite (.const True) hq).congr fun _ => by simp [or_iff_not_imp_left]
@[ptime] theorem PDec.iff (hp : PDec e p) (hq : PDec e q) : PDec e fun a => p a ↔ q a := by
  classical exact (hp.ite hq hq.not).congr fun a => by split <;> simp [*]
theorem PDec.imp (hp : PDec e p) (hq : PDec e q) : PDec e fun a => p a → q a := by
  classical exact (hp.ite hq (.const True)).congr fun _ => by simp
end
@[ptime] theorem PDec.ne {f g : ∀ a, β a} (hf : PTime e f) (hg : PTime e g) : PDec e fun a => f a ≠ g a :=
  (PDec.eq hf hg).not
/-- An implication in which the conclusion depends on the premise. -/
theorem PDec.dimp {p : α → Prop} {q : ∀ a, p a → Prop} (hp : PDec e p) (hq : PDec (sub e p) fun x => q x.1 x.2) :
    PDec e fun a => ∀ h, q a h :=
  hp.branch (hq.congr fun x => ⟨fun h => h x.2, fun h _ => h⟩)
    ((PDec.const True).congr fun x => by simp [x.2])
@[ptime] theorem PDec.dand {p : α → Prop} {q : ∀ a, p a → Prop} (hp : PDec e p)
    (hq : PDec (sub e p) fun x => q x.1 x.2) : PDec e fun a => ∃ h, q a h :=
  hp.branch (hq.congr fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩)
    ((PDec.const False).congr fun x => by simp [x.2])

/-! ## Rules for pairs, subtypes, options, sums and lists -/

@[ptime] theorem PTime.pair {f : ∀ a, β a} {g : ∀ a, γ a} (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => (f a, g a) := PTree.node hf hg
@[ptime] theorem PTime.fst {f : ∀ a, β a × γ a} (hf : PTime e f) : PTime e fun a => (f a).1 := PTree.fst hf
@[ptime] theorem PTime.snd {f : ∀ a, β a × γ a} (hf : PTime e f) : PTime e fun a => (f a).2 := PTree.snd hf
theorem PSize.pair {f : ∀ a, β a} {g : ∀ a, γ a} (hf : PSize e f) (hg : PSize e g) : PSize e fun a => (f a, g a) :=
  (hf.add hg).add (.const 1)
/-- Comparing codes gives a linear order that is computed. -/
theorem PDec.codeOrder_lt : PDec (ext e fun a => β a × β a) fun p => (codeOrder (β p.1)).lt p.2.1 p.2.2 :=
  (PDec.enc_le PTime.var.snd PTime.var.fst).not.congr fun p => (not_le (a := enc p.2.2)).symm
section
variable {δ : ∀ a, β a → Type} [∀ a b, Coded (δ a b)]
@[ptime] theorem PTime.sigmaMk {f : ∀ a, β a} {g : ∀ a, δ a (f a)} (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => (⟨f a, g a⟩ : Σ b, δ a b) := PTree.node hf hg
@[ptime] theorem PTime.sigmaFst {f : ∀ a, Σ b, δ a b} (hf : PTime e f) : PTime e fun a => (f a).1 := PTree.fst hf
@[ptime] theorem PTime.sigmaSnd {f : ∀ a, Σ b, δ a b} (hf : PTime e f) : PTime e fun a => (f a).2 := PTree.snd hf

/-- A variable ranging over pairs is split into two variables. -/
theorem ptree_ext_sigma :
    PTree (ext e fun a => Σ b, δ a b) fun p => ext (ext e β) (fun q => δ q.1 q.2) ⟨⟨p.1, p.2.1⟩, p.2.2⟩ :=
  (ptree_ext.node PTime.var.sigmaFst).node PTime.var.sigmaSnd
end
@[ptime] theorem PTime.subtypeVal {p : ∀ a, β a → Prop} {f : ∀ a, Subtype (p a)} (hf : PTime e f) :
    PTime e fun a => (f a).1 := hf
@[ptime] theorem PTime.subtypeMk {p : ∀ a, β a → Prop} {f : ∀ a, β a} {h : ∀ a, p a (f a)} (hf : PTime e f) :
    PTime e fun a => (⟨f a, h a⟩ : Subtype (p a)) := hf
@[ptime] theorem PTime.finVal {n : α → ℕ} {f : ∀ a, Fin (n a)} (hf : PTime e f) : PTime e fun a => (f a).val := hf
@[ptime] theorem PTime.finMk {n f : α → ℕ} {h : ∀ a, f a < n a} (hf : PTime e f) :
    PTime e fun a => (⟨f a, h a⟩ : Fin (n a)) := hf
@[ptime] theorem PTime.zmodVal {n : α → ℕ} [∀ a, NeZero (n a)] {f : ∀ a, ZMod (n a)} (hf : PTime e f) :
    PTime e fun a => (f a).val := hf
theorem PTime.of_val {n : α → ℕ} [∀ a, NeZero (n a)] {f : ∀ a, ZMod (n a)} (h : PTime e fun a => (f a).val) :
    PTime e f := h
@[ptime] theorem PTime.none : PTime e fun a => (none : Option (β a)) := PTree.const .nil
@[ptime] theorem PTime.some {f : ∀ a, β a} (hf : PTime e f) : PTime e fun a => some (f a) := PTree.node hf (.const .nil)
/-- Extracting the value from an option known to contain one. -/
theorem PTime.of_some {f : ∀ a, β a} (h : PTime e fun a => Option.some (f a)) : PTime e f := PTree.fst h
/-- Case analysis on an option, where the type of the result depends on the value analysed. -/
theorem PTime.optionCases {δ : ∀ a, Option (β a) → Type} [∀ a o, Coded (δ a o)] {f : ∀ a o, δ a o}
    {o : ∀ a, Option (β a)} (ho : PTime e o) (hn : PTime e fun a => f a .none)
    (hs : PTime (ext e β) fun p => f p.1 (.some p.2)) : PTime e fun a => f a (o a) := by
  have some (a : {a // enc (o a) ≠ .nil}) : ∃ b, o a.1 = .some b :=
    Option.ne_none_iff_exists'.1 fun h => a.2 (by rw [h]; rfl)
  choose b hb using some
  have same (a : α) {x y} (h : x = y) : enc (f a x) = enc (f a y) := by rw [h]
  refine PTree.dite ho (PTree.congr (hs.pull (fun a => ⟨a.1, b a⟩) (PTree.self.node ?_)) fun a => same _ (hb a))
    (PTree.congr hn.restrict fun a => same _ (enc_injective a.2))
  exact (PTree.fst ho.restrict).congr fun a => by dsimp only; rw [hb]; rfl
@[ptime] theorem PTime.optionElim {o : ∀ a, Option (β a)} {b : ∀ a, γ a} {f : ∀ a, β a → γ a} (ho : PTime e o)
    (hb : PTime e b) (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => (o a).elim (b a) (f a) :=
  PTime.optionCases (f := fun a o => o.elim (b a) (f a)) ho hb hf
/-- Case analysis on an option; each branch need only be computable on the parameters that select it. -/
theorem PTime.optionElim_of_eq {o : ∀ a, Option (β a)} {b : ∀ a, γ a} {f : ∀ a, β a → γ a} (ho : PTime e o)
    (hb : PTime (sub e fun a => o a = .none) fun p => b p.1)
    (hf : PTime (sub (ext e β) fun p => o p.1 = .some p.2) fun p => f p.1.1 p.1.2) :
    PTime e fun a => (o a).elim (b a) (f a) := by
  have ex (p : {a // ¬o a = .none}) : ∃ x, o p.1 = .some x := Option.ne_none_iff_exists'.1 p.2
  choose x hx using ex
  have value : PTime (sub e fun a => ¬o a = .none) x := .of_some (ho.restrict.congr fun p => (hx p).symm)
  refine (PDec.eq ho .none).branch (PTime.congr hb fun p => by simp [p.2])
    (PTime.congr (hf.pull (fun p => ⟨⟨p.1, x p⟩, hx p⟩) value.ptree_ext) fun p => by simp [hx p])
@[ptime] theorem PTime.optionMap {o : ∀ a, Option (β a)} {f : ∀ a, β a → γ a} (ho : PTime e o)
    (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => (o a).map (f a) :=
  PTime.optionCases (f := fun a o => o.map (f a)) ho .none hf.some
@[ptime] theorem PTime.optionBind {o : ∀ a, Option (β a)} {f : ∀ a, β a → Option (γ a)} (ho : PTime e o)
    (hf : PTime (ext e β) fun p => f p.1 p.2) : PTime e fun a => (o a).bind (f a) :=
  PTime.optionCases (f := fun a o => o.bind (f a)) ho .none hf
@[ptime] theorem PTime.optionGetD {o : ∀ a, Option (β a)} {b : ∀ a, β a} (ho : PTime e o) (hb : PTime e b) :
    PTime e fun a => (o a).getD (b a) :=
  PTime.optionCases (f := fun a o => o.getD (b a)) ho hb .var
@[ptime] theorem PTime.inl {f : ∀ a, β a} (hf : PTime e f) : PTime e fun a => (Sum.inl (f a) : β a ⊕ γ a) :=
  PTree.node (.const .nil) hf
@[ptime] theorem PTime.inr {f : ∀ a, γ a} (hf : PTime e f) : PTime e fun a => (Sum.inr (f a) : β a ⊕ γ a) :=
  PTree.node (.const _) hf
/-- Case analysis on a sum, where the type of the result depends on the value analysed. -/
theorem PTime.sumCases {δ : ∀ a, β a ⊕ γ a → Type} [∀ a s, Coded (δ a s)] {f : ∀ a s, δ a s}
    {s : ∀ a, β a ⊕ γ a} (hs : PTime e s) (hl : PTime (ext e β) fun p => f p.1 (.inl p.2))
    (hr : PTime (ext e γ) fun p => f p.1 (.inr p.2)) : PTime e fun a => f a (s a) := by
  have right (a : {a // (enc (s a)).fst ≠ .nil}) : ∃ c, s a.1 = .inr c := by
    obtain ⟨a, h⟩ := a
    cases hs : s a with
    | inl => exact absurd (by rw [hs]; rfl) h
    | inr c => exact ⟨c, rfl⟩
  have left (a : {a // (enc (s a)).fst = .nil}) : ∃ b, s a.1 = .inl b := by
    obtain ⟨a, h⟩ := a
    cases hs : s a with
    | inl b => exact ⟨b, rfl⟩
    | inr => exact absurd (hs ▸ h) Tree.noConfusion
  choose c hc using right
  choose b hb using left
  have same (a : α) {x y} (h : x = y) : enc (f a x) = enc (f a y) := by rw [h]
  refine (PTree.fst hs).dite
    (PTree.congr (hr.pull (fun a => ⟨a.1, c a⟩) (PTree.self.node ?_)) fun a => same _ (hc a))
    (PTree.congr (hl.pull (fun a => ⟨a.1, b a⟩) (PTree.self.node ?_)) fun a => same _ (hb a))
  · exact (PTree.snd hs.restrict).congr fun a => by dsimp only; rw [hc]; rfl
  · exact (PTree.snd hs.restrict).congr fun a => by dsimp only; rw [hb]; rfl
@[ptime] theorem PTime.sumElim {s : ∀ a, β a ⊕ γ a} {f : ∀ a, β a → ι a} {g : ∀ a, γ a → ι a} (hs : PTime e s)
    (hf : PTime (ext e β) fun p => f p.1 p.2) (hg : PTime (ext e γ) fun p => g p.1 p.2) :
    PTime e fun a => Sum.elim (f a) (g a) (s a) :=
  PTime.sumCases (f := fun a s => Sum.elim (f a) (g a) s) hs hf hg

@[ptime] theorem PTime.getLeft? {s : ∀ a, β a ⊕ γ a} (hs : PTime e s) : PTime e fun a => (s a).getLeft? :=
  PTime.sumCases (f := fun _ s => s.getLeft?) hs PTime.var.some .none
@[ptime] theorem PTime.getRight? {s : ∀ a, β a ⊕ γ a} (hs : PTime e s) : PTime e fun a => (s a).getRight? :=
  PTime.sumCases (f := fun _ s => s.getRight?) hs .none PTime.var.some
theorem PDec.optionCases {f : ∀ a, Option (β a) → Prop} {o : ∀ a, Option (β a)} (ho : PTime e o)
    (hn : PDec e fun a => f a .none) (hs : PDec (ext e β) fun p => f p.1 (.some p.2)) : PDec e fun a => f a (o a) :=
  open Classical in PTime.optionCases (f := fun a o => Decidable.decide (f a o)) ho hn hs
theorem PDec.sumCases {f : ∀ a, β a ⊕ γ a → Prop} {s : ∀ a, β a ⊕ γ a} (hs : PTime e s)
    (hl : PDec (ext e β) fun p => f p.1 (.inl p.2)) (hr : PDec (ext e γ) fun p => f p.1 (.inr p.2)) :
    PDec e fun a => f a (s a) :=
  open Classical in PTime.sumCases (f := fun a s => Decidable.decide (f a s)) hs hl hr
@[ptime] theorem PDec.sumElim {s : ∀ a, β a ⊕ γ a} {p : ∀ a, β a → Prop} {q : ∀ a, γ a → Prop} (hs : PTime e s)
    (hp : PDec (ext e β) fun x => p x.1 x.2) (hq : PDec (ext e γ) fun x => q x.1 x.2) :
    PDec e fun a => Sum.elim (p a) (q a) (s a) := .sumCases (f := fun a => Sum.elim (p a) (q a)) hs hp hq
@[ptime] theorem PTime.elim0 {i : α → Fin 0} : PTime e fun a => ((i a).elim0 : β a) :=
  (PTree.const .nil).congr fun a => (i a).elim0
@[ptime] theorem PTime.nil : PTime e fun a => ([] : List (β a)) := PTree.const .nil
@[ptime] theorem PTime.cons {x : ∀ a, β a} {l : ∀ a, List (β a)} (hx : PTime e x) (hl : PTime e l) :
    PTime e fun a => x a :: l a := PTree.node hx hl
@[ptime] theorem PTime.head? {l : ∀ a, List (β a)} (hl : PTime e l) : PTime e fun a => (l a).head? :=
  (PTree.cond hl ((PTree.fst hl).node (.const .nil)) (.const .nil)).congr fun a => by dsimp only; cases l a <;> rfl
@[ptime] theorem PTime.tail {l : ∀ a, List (β a)} (hl : PTime e l) : PTime e fun a => (l a).tail :=
  (PTree.snd hl).congr fun a => by dsimp only; cases l a <;> rfl

/-! ## Case analysis on the parameters -/

/-- Case analysis along a cover of the parameters by finitely many families `A i`, given that the index of
some family containing a parameter is computable from that parameter. -/
theorem PTree.of_cover {I : Type} [Coded I] [Finite I] {g : α → Tree} {idx : α → I} (hidx : PTime e idx)
    {A : I → Type v} (ψ : ∀ i, A i → α) (onto : ∀ a, ∃ x, ψ (idx a) x = a)
    (h : ∀ i, PTree (fun x => e (ψ i x)) fun x => g (ψ i x)) : PTree e g := by
  have part (l : List I) : PTree (sub e fun a => idx a ∈ l) fun p => g p.1 := by
    induction l with
    | nil => exact PTree.self.congr fun p => nomatch p.2
    | cons i l ih =>
      refine (PDec.eq hidx.restrict (.const i)).branch ?_
        (ih.pull (fun p : {p : {a // idx a ∈ i :: l} // ¬idx p.1 = i} => ⟨p.1.1,
          (List.mem_cons.1 p.1.2).resolve_left p.2⟩) .self)
      have ex (p : {p : {a // idx a ∈ i :: l} // idx p.1 = i}) : ∃ x, ψ i x = p.1.1 :=
        (congrArg (fun j => ∃ x, ψ j x = p.1.1) p.2).mp (onto p.1.1)
      choose x hx using ex
      exact ((h i).pull x (PTree.self.congr fun p => congrArg e (hx p))).congr fun p => congrArg g (hx p).symm
  exact (part (allOf I)).pull (fun a => ⟨a, mem_allOf _⟩) .self

end Complexity
