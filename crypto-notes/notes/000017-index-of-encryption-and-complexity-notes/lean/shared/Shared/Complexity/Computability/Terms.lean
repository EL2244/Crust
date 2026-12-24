import Shared.Complexity.Computability.Attr
import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Complexity.PolyTime.Calculus.Algebra

/-!
# The calculus without a bound on the time

`CTree`, `CTime`, `CDec` and `CListed` are `PTree`, `PTime`, `PDec` and `Listed` with any number of steps allowed. As
there, `e a` is the code of the parameters, `ext e β` adds a variable and `sub e c` adds a condition.
-/

noncomputable section

namespace Complexity

universe u v

section Definitions
variable {α : Type u}

/-- There is a single term that on the input `e a` outputs `g a`. -/
def CTree (e g : α → Tree) : Prop := ∃ t : Term, ∀ a, ∃ s, Eval t (e a) (g a) s

/-- Given the code `e a`, the value `f a` is computable. -/
def CTime (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop := CTree e fun a => enc (f a)

open Classical in
/-- Given the code `e a`, it is decidable whether `p a`. -/
def CDec (e : α → Tree) (p : α → Prop) : Prop := CTime e fun a => decide (p a)

/-- Given the code `e a`, the list of all elements of the finite type `ι a` is computable. -/
def CListed (e : α → Tree) (ι : α → Type) [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] : Prop := CTime e fun a => allOf (ι a)

end Definitions

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree}

/-! ## Trees -/

section Trees
variable {f g : α → Tree}

theorem PTree.ctree (h : PTree e g) : CTree e g := let ⟨t, s, _, ev⟩ := h; ⟨t, fun a => ⟨s a, ev a⟩⟩
theorem CTree.congr (h : CTree e g) (eq : ∀ a, f a = g a) : CTree e f := (funext eq : f = g) ▸ h
theorem CTree.self : CTree e e := PTree.self.ctree
theorem CTree.const (x : Tree) : CTree e fun _ => x := (PTree.const x).ctree
theorem CTree.node (hf : CTree e f) (hg : CTree e g) : CTree e fun a => .node (f a) (g a) :=
  let ⟨t, ev⟩ := hf
  let ⟨t', ev'⟩ := hg
  ⟨.pair t t', fun a => ⟨_, .pair (ev a).choose_spec (ev' a).choose_spec⟩⟩
/-- Composition: a computation is run on codes that another computation produces. -/
theorem CTree.along (h : CTree e g) (φ : α' → α) (hφ : CTree e' fun a => e (φ a)) : CTree e' fun a => g (φ a) :=
  let ⟨t, ev⟩ := h
  let ⟨t', ev'⟩ := hφ
  ⟨.comp t t', fun a => ⟨_, .comp (ev' a).choose_spec (ev (φ a)).choose_spec⟩⟩
/-- What takes polynomial time from computable data is computable. -/
theorem CTree.lift (hf : CTree e f) (h : PTree f g) : CTree e g := h.ctree.along id hf
theorem CTree.fst (h : CTree e g) : CTree e fun a => (g a).fst := h.lift PTree.self.fst
theorem CTree.snd (h : CTree e g) : CTree e fun a => (g a).snd := h.lift PTree.self.snd
theorem PTree.of_node_left (h : PTree e fun a => .node (f a) (g a)) : PTree e f := h.fst
theorem PTree.of_node_right (h : PTree e fun a => .node (f a) (g a)) : PTree e g := h.snd

/-- Branching, where each branch needs to be computable only on the parameters at which it is taken. -/
theorem CTree.dite {c : α → Tree} (hc : CTree e c)
    (hf : CTree (fun a : {a // c a ≠ .nil} => e a.1) fun a => g a.1)
    (hg : CTree (fun a : {a // c a = .nil} => e a.1) fun a => g a.1) : CTree e g := by
  obtain ⟨tc, evc⟩ := hc
  obtain ⟨tf, evf⟩ := hf
  obtain ⟨tg, evg⟩ := hg
  refine ⟨.ite tc tf tg, fun a => ?_⟩
  obtain ⟨s, ev⟩ := evc a
  by_cases h : c a = .nil
  · exact ⟨_, .no (h ▸ ev) (evg ⟨a, h⟩).choose_spec⟩
  · exact ⟨_, .yes ev h (evf ⟨a, h⟩).choose_spec⟩

/-- The while loop, run along a trajectory of `n a` steps. -/
theorem CTree.loop {σ c : α → ℕ → Tree} {n : α → ℕ} (start : CTree e fun a => σ a 0)
    (test : CTree (fun p : α × ℕ => σ p.1 p.2) fun p => c p.1 p.2)
    (go : ∀ a, ∀ i < n a, c a i ≠ .nil) (stop : ∀ a, c a (n a) = .nil)
    (step : CTree (fun p : α × ℕ => σ p.1 p.2) fun p => σ p.1 (p.2 + 1)) : CTree e fun a => σ a (n a) := by
  obtain ⟨t₀, ev₀⟩ := start
  obtain ⟨tc, evc⟩ := test
  obtain ⟨tf, evf⟩ := step
  have rest (a j) : ∀ i, i + j = n a → ∃ s, Eval (.loop tc tf) (σ a i) (σ a (n a)) s := by
    induction j with
    | zero =>
      rintro i (rfl : i = n a)
      obtain ⟨s, ev : Eval tc (σ a (n a)) (c a (n a)) s⟩ := evc (a, n a)
      exact ⟨_, .done (stop a ▸ ev)⟩
    | succ j ih =>
      intro i hi
      exact ⟨_, .again (evc (a, i)).choose_spec (go a i (by omega)) (evf (a, i)).choose_spec
        (ih (i + 1) (by omega)).choose_spec⟩
  exact ⟨.comp (.loop tc tf) t₀, fun a => ⟨_, .comp (ev₀ a).choose_spec (rest a (n a) 0 (by omega)).choose_spec⟩⟩

end Trees

variable {β γ ι : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (ι a)]

/-! ## Contexts -/

theorem PTime.ctime {f : ∀ a, β a} (h : PTime e f) : CTime e f := PTree.ctree h
theorem PDec.cdec {p : α → Prop} (h : PDec e p) : CDec e p := PTree.ctree h
theorem CTime.congr {f g : ∀ a, β a} (h : CTime e f) (eq : ∀ a, g a = f a) : CTime e g := (funext eq : g = f) ▸ h
theorem CDec.congr {p q : α → Prop} (h : CDec e p) (eq : ∀ a, q a ↔ p a) : CDec e q :=
  (funext fun a => propext (eq a) : q = p) ▸ h
theorem CTime.const {β : Type} [Coded β] (b : β) : CTime e fun _ => b := CTree.const _
theorem CDec.const (p : Prop) : CDec e fun _ => p := CTree.const _
theorem CListed.const (β : Type) [Coded β] [Finite β] : CListed e fun _ => β := CTree.const _
@[computable] theorem CTime.self {α : Type} [Coded α] : CTime (enc : α → Tree) fun a => a := CTree.self
@[computable] theorem CTime.var : CTime (ext e ι) fun p => p.2 := PTime.var.ctime

theorem CTime.along {f : ∀ a, β a} (h : CTime e f) (φ : α' → α) (hφ : CTree e' fun a => e (φ a)) :
    CTime e' fun a => f (φ a) := CTree.along h φ hφ
theorem CDec.along {p : α → Prop} (h : CDec e p) (φ : α' → α) (hφ : CTree e' fun a => e (φ a)) :
    CDec e' fun a => p (φ a) := CTree.along h φ hφ
theorem CListed.along [∀ a, Finite (ι a)] (h : CListed e ι) (φ : α' → α) (hφ : CTree e' fun a => e (φ a)) :
    CListed e' fun a => ι (φ a) := CTree.along h φ hφ
theorem CTime.pull {f : ∀ a, β a} (h : CTime e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    CTime e' fun a => f (φ a) := h.along φ hφ.ctree
theorem CDec.pull {p : α → Prop} (h : CDec e p) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    CDec e' fun a => p (φ a) := h.along φ hφ.ctree
theorem CListed.pull [∀ a, Finite (ι a)] (h : CListed e ι) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    CListed e' fun a => ι (φ a) := h.along φ hφ.ctree

theorem CTime.weaken {f : ∀ a, β a} (h : CTime e f) : CTime (ext e ι) fun p => f p.1 := h.pull _ Complexity.ptree_ext
theorem CTime.restrict {f : ∀ a, β a} {c : α → Prop} (h : CTime e f) : CTime (sub e c) fun p => f p.1 :=
  h.pull _ ptree_sub
/-- A computed value is substituted for the last variable. -/
theorem CTime.subst {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] {f : ∀ a i, δ a i} {i : ∀ a, ι a}
    (h : CTime (ext e ι) fun p => f p.1 p.2) (hi : CTime e i) : CTime e fun a => f a (i a) :=
  h.along (fun a => ⟨a, i a⟩) (CTree.self.node hi)

/-! ## Case distinctions -/

theorem CDec.branch {c : α → Prop} {g : α → Tree} (hc : CDec e c) (yes : CTree (sub e c) fun p => g p.1)
    (no : CTree (sub e fun a => ¬c a) fun p => g p.1) : CTree e g :=
  CTree.dite hc (yes.along (fun a : {_a // _} => ⟨a.1, by simpa [enc_bool_eq_nil] using a.2⟩) .self)
    (no.along (fun a : {_a // _} => ⟨a.1, by simpa [enc_bool_eq_nil] using a.2⟩) .self)
@[computable] theorem CTime.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → β a} {g : ∀ a, ¬c a → β a}
    (hc : CDec e c) (hf : CTime (sub e c) fun p => f p.1 p.2) (hg : CTime (sub e fun a => ¬c a) fun p => g p.1 p.2) :
    CTime e fun a => if h : c a then f a h else g a h :=
  hc.branch (CTree.congr hf fun p => congrArg enc (dite_eq_left p.2))
    (CTree.congr hg fun p => congrArg enc (dite_eq_right p.2))
theorem CDec.dimp {p : α → Prop} {q : ∀ a, p a → Prop} (hp : CDec e p) (hq : CDec (sub e p) fun x => q x.1 x.2) :
    CDec e fun a => ∀ h, q a h :=
  hp.branch (hq.congr fun x => ⟨fun h => h x.2, fun h _ => h⟩)
    ((CDec.const True).congr fun x => by simp [x.2])
@[computable] theorem CDec.dand {p : α → Prop} {q : ∀ a, p a → Prop} (hp : CDec e p)
    (hq : CDec (sub e p) fun x => q x.1 x.2) : CDec e fun a => ∃ h, q a h :=
  hp.branch (hq.congr fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩)
    ((CDec.const False).congr fun x => by simp [x.2])
theorem CTime.optionCases {δ : ∀ a, Option (β a) → Type} [∀ a o, Coded (δ a o)] {f : ∀ a o, δ a o}
    {o : ∀ a, Option (β a)} (ho : CTime e o) (hn : CTime e fun a => f a .none)
    (hs : CTime (ext e β) fun p => f p.1 (.some p.2)) : CTime e fun a => f a (o a) := by
  have some (a : {a // enc (o a) ≠ .nil}) : ∃ b, o a.1 = .some b :=
    Option.ne_none_iff_exists'.1 fun h => a.2 (by rw [h]; rfl)
  choose b hb using some
  have same (a : α) {x y} (h : x = y) : enc (f a x) = enc (f a y) := by rw [h]
  refine CTree.dite ho (CTree.congr (hs.along (fun a => ⟨a.1, b a⟩) (CTree.self.node ?_)) fun a => same _ (hb a))
    (CTree.congr hn.restrict fun a => same _ (enc_injective a.2))
  exact (CTree.fst ho.restrict).congr fun a => by dsimp only; rw [hb]; rfl
@[computable] theorem CTime.optionElim {o : ∀ a, Option (β a)} {b : ∀ a, γ a} {f : ∀ a, β a → γ a} (ho : CTime e o)
    (hb : CTime e b) (hf : CTime (ext e β) fun p => f p.1 p.2) : CTime e fun a => (o a).elim (b a) (f a) :=
  CTime.optionCases (f := fun a o => o.elim (b a) (f a)) ho hb hf
@[computable] theorem CTime.optionMap {o : ∀ a, Option (β a)} {f : ∀ a, β a → γ a} (ho : CTime e o)
    (hf : CTime (ext e β) fun p => f p.1 p.2) : CTime e fun a => (o a).map (f a) :=
  CTime.optionCases (f := fun a o => o.map (f a)) ho (CTree.const .nil) (CTree.node hf (.const .nil))
@[computable] theorem CTime.optionBind {o : ∀ a, Option (β a)} {f : ∀ a, β a → Option (γ a)} (ho : CTime e o)
    (hf : CTime (ext e β) fun p => f p.1 p.2) : CTime e fun a => (o a).bind (f a) :=
  CTime.optionCases (f := fun a o => o.bind (f a)) ho (CTree.const .nil) hf
theorem CTime.sumCases {δ : ∀ a, β a ⊕ γ a → Type} [∀ a s, Coded (δ a s)] {f : ∀ a s, δ a s}
    {s : ∀ a, β a ⊕ γ a} (hs : CTime e s) (hl : CTime (ext e β) fun p => f p.1 (.inl p.2))
    (hr : CTime (ext e γ) fun p => f p.1 (.inr p.2)) : CTime e fun a => f a (s a) := by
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
  refine (CTree.fst hs).dite
    (CTree.congr (hr.along (fun a => ⟨a.1, c a⟩) (CTree.self.node ?_)) fun a => same _ (hc a))
    (CTree.congr (hl.along (fun a => ⟨a.1, b a⟩) (CTree.self.node ?_)) fun a => same _ (hb a))
  · exact (CTree.snd hs.restrict).congr fun a => by dsimp only; rw [hc]; rfl
  · exact (CTree.snd hs.restrict).congr fun a => by dsimp only; rw [hb]; rfl
@[computable] theorem CTime.sumElim {s : ∀ a, β a ⊕ γ a} {f : ∀ a, β a → ι a} {g : ∀ a, γ a → ι a} (hs : CTime e s)
    (hf : CTime (ext e β) fun p => f p.1 p.2) (hg : CTime (ext e γ) fun p => g p.1 p.2) :
    CTime e fun a => Sum.elim (f a) (g a) (s a) :=
  CTime.sumCases (f := fun a s => Sum.elim (f a) (g a) s) hs hf hg
theorem CDec.optionCases {f : ∀ a, Option (β a) → Prop} {o : ∀ a, Option (β a)} (ho : CTime e o)
    (hn : CDec e fun a => f a .none) (hs : CDec (ext e β) fun p => f p.1 (.some p.2)) : CDec e fun a => f a (o a) :=
  open Classical in CTime.optionCases (f := fun a o => Decidable.decide (f a o)) ho hn hs
theorem CDec.sumCases {f : ∀ a, β a ⊕ γ a → Prop} {s : ∀ a, β a ⊕ γ a} (hs : CTime e s)
    (hl : CDec (ext e β) fun p => f p.1 (.inl p.2)) (hr : CDec (ext e γ) fun p => f p.1 (.inr p.2)) :
    CDec e fun a => f a (s a) :=
  open Classical in CTime.sumCases (f := fun a s => Decidable.decide (f a s)) hs hl hr
@[computable] theorem CDec.sumElim {s : ∀ a, β a ⊕ γ a} {p : ∀ a, β a → Prop} {q : ∀ a, γ a → Prop} (hs : CTime e s)
    (hp : CDec (ext e β) fun x => p x.1 x.2) (hq : CDec (ext e γ) fun x => q x.1 x.2) :
    CDec e fun a => Sum.elim (p a) (q a) (s a) := .sumCases (f := fun a => Sum.elim (p a) (q a)) hs hp hq

/-! ## Tables -/

/-- A function of a variable of finite type can be looked up in its table. -/
theorem PTime.of_table [∀ a, Finite (ι a)] {δ : (Σ a, ι a) → Type} [∀ p, Coded (δ p)] {g : ∀ p, δ p}
    (h : PTime e fun a (i : ι a) => g ⟨a, i⟩) : PTime (ext e ι) g := h.unlam
open Classical in
theorem PDec.of_table [∀ a, Finite (ι a)] {q : (Σ a, ι a) → Prop}
    (h : PTime e fun a (i : ι a) => decide (q ⟨a, i⟩)) : PDec (ext e ι) q := h.unlam

theorem CTime.app [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] (f : ∀ a i, δ a i) (i : ∀ a, ι a)
    (hf : CTime e f) (hi : CTime e i) : CTime e fun a => f a (i a) :=
  (CTree.node hf hi).lift (PTime.app f i PTree.self.of_node_left PTree.self.of_node_right)

end Complexity
