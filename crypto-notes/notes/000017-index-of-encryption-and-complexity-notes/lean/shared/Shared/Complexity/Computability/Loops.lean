import Shared.Complexity.Computability.Tactic

/-! # Recursion, search, lists and tables, with no bound on the time -/

noncomputable section

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {β γ ι : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (ι a)]
  {m n : α → ℕ} {l : ∀ a, List (β a)}

theorem CDec.imp {p q : α → Prop} (hp : CDec e p) (hq : CDec e q) : CDec e fun a => p a → q a :=
  CDec.congr (p := fun a => ¬p a ∨ q a) (by computable) fun _ => imp_iff_not_or

@[computable] theorem CDec.mem_setOf {δ : α → Type} {p : ∀ a, δ a → Prop} {x : ∀ a, δ a}
    (h : CDec e fun a => p a (x a)) : CDec e fun a => x a ∈ {y | p a y} := h

/-! ## Numbers -/

/-- A sequence given by a recurrence is followed up to the first index with the property `q`. -/
theorem CTime.until {F : ∀ a, ℕ → β a} {step : ∀ a, ℕ → β a → β a} {q : α → ℕ → Prop}
    (eq : ∀ a i, F a (i + 1) = step a i (F a i)) (start : CTime e fun a => F a 0)
    (hs : CTime (ext e fun a => ℕ × β a) fun p => step p.1 p.2.1 p.2.2)
    (hq : CDec (ext e fun _ => ℕ) fun p => q p.1 p.2) (stop : ∀ a, q a (n a)) (go : ∀ a, ∀ i < n a, ¬q a i) :
    CTime e fun a => (n a, F a (n a)) := by
  classical
  let state (p : α × ℕ) : Σ a, ℕ × β a := ⟨p.1, p.2, F p.1 p.2⟩
  have first : CTime e fun a => ((0 : ℕ), F a 0) := CTree.node (.const _) start
  have test : CTime (ext e fun a => ℕ × β a) fun p => decide ¬q p.1 p.2.1 := by computable
  have next : CTime (ext e fun a => ℕ × β a) fun p => (p.2.1 + 1, step p.1 p.2.1 p.2.2) := by computable
  exact CTree.snd (CTree.loop (σ := fun a i => ext e (fun a => ℕ × β a) (state (a, i)))
    (c := fun a i => enc (decide ¬q a i)) (n := n) (CTree.self.node first) (CTree.along test state .self)
    (fun a i h => by simpa [enc_bool_eq_nil] using go a i h) (fun a => by simpa [enc_bool_eq_nil] using stop a)
    (((Complexity.ptree_ext.ctree.node next).along state .self).congr fun p =>
      congrArg (fun y => Tree.node (e p.1) (enc (p.2 + 1, y))) (eq p.1 p.2)))

/-- Primitive recursion. -/
theorem CTime.natRec {F : ∀ a, ℕ → β a} (step : ∀ a, ℕ → β a → β a) (eq : ∀ a i, F a (i + 1) = step a i (F a i))
    (hn : CTime e n) (start : CTime e fun a => F a 0)
    (hs : CTime (ext e fun a => ℕ × β a) fun p => step p.1 p.2.1 p.2.2) : CTime e fun a => F a (n a) :=
  CTree.snd (CTime.until (n := n) (q := fun a i => i = n a) eq start hs (by computable) (fun _ => rfl) fun _ _ h => h.ne)

/-- Unbounded search. -/
@[computable] theorem CTime.find {q : α → ℕ → Prop} [∀ a, DecidablePred (q a)] {ex : ∀ a, ∃ i, q a i}
    (hq : CDec (ext e fun _ => ℕ) fun p => q p.1 p.2) : CTime e fun a => Nat.find (ex a) :=
  CTree.fst (CTime.until (F := fun _ _ => ()) (step := fun _ _ _ => ()) (fun _ _ => rfl) (.const _) (.const _) hq
    (fun a => Nat.find_spec (ex a)) fun a _ h => Nat.find_min (ex a) h)

@[computable] theorem CTime.iterate {f : ∀ a, β a → β a} {x : ∀ a, β a} (hn : CTime e n) (hx : CTime e x)
    (hf : CTime (ext e β) fun p => f p.1 p.2) : CTime e fun a => (f a)^[n a] (x a) :=
  CTime.natRec (F := fun a i => (f a)^[i] (x a)) (fun a _ y => f a y) (fun _ _ => Function.iterate_succ_apply' ..) hn hx
    (by computable)

/-! ## Lists -/

@[computable] theorem CTime.foldl {f : ∀ a, γ a → β a → γ a} {x : ∀ a, γ a} (hl : CTime e l) (hx : CTime e x)
    (hf : CTime (ext e fun a => γ a × β a) fun p => f p.1 p.2.1 p.2.2) : CTime e fun a => (l a).foldl (f a) (x a) := by
  refine (CTime.natRec (F := fun a i => ((l a).take i).foldl (f a) (x a)) (n := fun a => (l a).length)
    (fun a i y => (l a)[i]?.elim y fun b => f a y b) (fun a i => ?_) (by computable) hx (by computable)).congr (by simp)
  rw [List.take_add_one]
  cases (l a)[i]? <;> simp

@[computable] theorem CTime.foldr {f : ∀ a, β a → γ a → γ a} {x : ∀ a, γ a} (hl : CTime e l) (hx : CTime e x)
    (hf : CTime (ext e fun a => β a × γ a) fun p => f p.1 p.2.1 p.2.2) : CTime e fun a => (l a).foldr (f a) (x a) :=
  CTime.congr (f := fun a => (l a).reverse.foldl (fun y b => f a b y) (x a)) (by computable) (by simp)

/-- Recursion on a list. -/
theorem CTime.listRec {F : ∀ a, List (β a) → γ a} (step : ∀ a, β a → List (β a) → γ a → γ a)
    (eq : ∀ a b s, F a (b :: s) = step a b s (F a s)) (hl : CTime e l) (start : CTime e fun a => F a [])
    (hs : CTime (ext e fun a => β a × List (β a) × γ a) fun p => step p.1 p.2.1 p.2.2.1 p.2.2.2) :
    CTime e fun a => F a (l a) := by
  have fold (a) (s : List (β a)) : s.foldr (fun b y => (b :: y.1, step a b y.1 y.2)) ([], F a []) = (s, F a s) := by
    induction s <;> simp [*]
  exact CTime.congr (f := fun a => ((l a).foldr (fun b y => (b :: y.1, step a b y.1 y.2)) ([], F a [])).2)
    (by computable) fun a => by rw [fold]

@[computable] theorem CTime.map {f : ∀ a, β a → γ a} (hl : CTime e l) (hf : CTime (ext e β) fun p => f p.1 p.2) :
    CTime e fun a => (l a).map (f a) :=
  CTime.listRec (F := fun a s => s.map (f a)) (fun a b _ y => f a b :: y) (fun _ _ _ => rfl) hl (CTree.const .nil)
    (by computable)
@[computable] theorem CTime.flatMap {f : ∀ a, β a → List (γ a)} (hl : CTime e l)
    (hf : CTime (ext e β) fun p => f p.1 p.2) : CTime e fun a => (l a).flatMap (f a) :=
  CTime.congr (f := fun a => ((l a).map (f a)).flatten) (by computable) fun _ => rfl
@[computable] theorem CTime.filterMap {f : ∀ a, β a → Option (γ a)} (hl : CTime e l)
    (hf : CTime (ext e β) fun p => f p.1 p.2) : CTime e fun a => (l a).filterMap (f a) :=
  CTime.listRec (F := fun a s => s.filterMap (f a)) (fun a b _ y => (f a b).elim y fun c => c :: y)
    (fun a b _ => by cases h : f a b <;> simp [h]) hl (CTree.const .nil) (by computable)
@[computable] theorem CTime.filter {f : ∀ a, β a → Bool} (hl : CTime e l) (hf : CTime (ext e β) fun p => f p.1 p.2) :
    CTime e fun a => (l a).filter (f a) :=
  CTime.listRec (F := fun a s => s.filter (f a)) (fun a b _ y => if f a b = true then b :: y else y)
    (fun _ _ _ => List.filter_cons) hl (CTree.const .nil) (by computable)
@[computable] theorem CTime.find? {f : ∀ a, β a → Bool} (hl : CTime e l) (hf : CTime (ext e β) fun p => f p.1 p.2) :
    CTime e fun a => (l a).find? (f a) :=
  CTime.congr (f := fun a => ((l a).filter (f a)).head?) (by computable) (by simp)
@[computable] theorem CDec.ballList {q : ∀ a, β a → Prop} (hl : CTime e l) (hq : CDec (ext e β) fun p => q p.1 p.2) :
    CDec e fun a => ∀ b ∈ l a, q a b := by
  classical
  exact CDec.congr (p := fun a => ((l a).filter fun b => decide ¬q a b) = []) (by computable) (by simp)
@[computable] theorem CDec.bexList {q : ∀ a, β a → Prop} (hl : CTime e l) (hq : CDec (ext e β) fun p => q p.1 p.2) :
    CDec e fun a => ∃ b ∈ l a, q a b := CDec.congr (p := fun a => ¬∀ b ∈ l a, ¬q a b) (by computable) (by simp)
@[computable] theorem CTime.all {f : ∀ a, β a → Bool} (hl : CTime e l) (hf : CTime (ext e β) fun p => f p.1 p.2) :
    CTime e fun a => (l a).all (f a) :=
  CTime.congr (f := fun a => decide (∀ b ∈ l a, f a b = true)) (by computable) fun _ => List.all_eq
@[computable] theorem CTime.any {f : ∀ a, β a → Bool} (hl : CTime e l) (hf : CTime (ext e β) fun p => f p.1 p.2) :
    CTime e fun a => (l a).any (f a) :=
  CTime.congr (f := fun a => decide (∃ b ∈ l a, f a b = true)) (by computable) fun _ => List.any_eq
@[computable] theorem CDec.ballLT {q : α → ℕ → Prop} (hn : CTime e n) (hq : CDec (ext e fun _ => ℕ) fun p => q p.1 p.2) :
    CDec e fun a => ∀ i < n a, q a i := CDec.congr (p := fun a => ∀ i ∈ List.range (n a), q a i) (by computable) (by simp)
@[computable] theorem CDec.bexLT {q : α → ℕ → Prop} (hn : CTime e n) (hq : CDec (ext e fun _ => ℕ) fun p => q p.1 p.2) :
    CDec e fun a => ∃ i < n a, q a i := CDec.congr (p := fun a => ∃ i ∈ List.range (n a), q a i) (by computable) (by simp)
@[computable] theorem CTime.sections {L : ∀ a, List (List (β a))} (hL : CTime e L) : CTime e fun a => (L a).sections :=
  CTime.listRec (F := fun _ s => s.sections) (fun _ b _ y => y.flatMap fun s => b.map fun x => x :: s) (fun _ _ _ => rfl) hL
    (CTree.const (.node .nil .nil)) (by computable)

/-! ## Finite types -/

section Finite
variable [∀ a, Finite (ι a)]

theorem CDec.all {q : ∀ a, ι a → Prop} (h : CListed e ι) (hq : CDec (ext e ι) fun p => q p.1 p.2) :
    CDec e fun a => ∀ i, q a i := (CDec.ballList h hq).congr fun _ => by simp

theorem CTime.lam {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)] {f : ∀ a i, δ a i} (h : CListed e ι)
    (hf : CTime (ext e ι) fun p => f p.1 p.2) : CTime e f :=
  CTime.map (f := fun a i => (⟨i, f a i⟩ : Σ i, δ a i)) h (CTree.node CTime.var hf)

theorem CListed.of_list {s : ∀ a, List (ι a)} (hs : CTime e s) (h : ∀ a i, i ∈ s a) : CListed e ι :=
  CTree.lift hs (Listed.of_list (l := s) PTree.self h)

end Finite

end Complexity
