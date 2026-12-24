import SizeDepth.Uniform.Descriptor
import SizeDepth.Formula.Rules

/-! Putting descriptors together: for a case distinction, a substitution, and a system of equations. -/

noncomputable section

namespace SizeDepth

open Complexity

variable {Ω Ω' ν : Type} [Coded ν] {ι κ : Ω → Type} [∀ ω, Coded (ι ω)] [∀ ω, Coded (κ ω)]
  {e : Ω → Tree} {e' : Ω' → Tree} {F G : ∀ ω, Expr ν (ι ω)}

theorem bounded_sigma {δ : ∀ ω, ι ω → Type} [∀ ω i, Coded (δ ω i)] (h : Bounded e ι)
    (h' : Bounded (ext e ι) fun p => δ p.1 p.2) : Bounded e fun ω => Σ i, δ ω i := by
  obtain ⟨c, hc, le'⟩ := h'
  obtain ⟨c', hc', le''⟩ := hc.exists_forall_le h
  obtain ⟨b, hb, le⟩ := h
  exact ⟨_, (hb.add hc').add (.const 1), fun a x =>
    Nat.succ_le_succ (Nat.add_le_add (le a x.1) ((le' ⟨a, x.1⟩ x.2).trans (le'' ⟨a, x.1⟩)))⟩

theorem Expr.child_subst {ν ι κ : Type} {a : Expr ν ι} (h : ∀ i, a ≠ .var i) (f : ι → Expr ν κ) (side : Bool) :
    (a.subst f).child side = (a.child side).subst f := by
  cases a <;> cases side <;> first | exact absurd rfl (h _) | rfl

namespace Uniform

theorem congr (h : Uniform e F) (eq : ∀ ω, G ω = F ω) : Uniform e G := (funext eq : G = F) ▸ h

theorem pull (h : Uniform e F) (φ : Ω' → Ω) (hφ : PTree e' fun ω => e (φ ω)) : Uniform e' fun ω => F (φ ω) :=
  let ⟨D⟩ := h
  ⟨{ Node := fun ω => D.Node (φ ω)
     expr := fun ω => D.expr (φ ω)
     root := fun ω => D.root (φ ω)
     child := fun ω => D.child (φ ω)
     expr_root := fun _ => D.expr_root _
     expr_child := fun _ => D.expr_child _
     short := D.short.pull φ hφ
     ptime_root := D.ptime_root.pull φ hφ
     ptime_child := fun side => (D.ptime_child side).pull _ (hφ.ext_map D.Node)
     ptime_label := D.ptime_label.pull _ (hφ.ext_map D.Node) }⟩

/-- A descriptor has to be right, and its names short, only at the nodes that it uses. -/
theorem intro (Node : Ω → Type) [∀ ω, Coded (Node ω)] (used : ∀ ω, Node ω → Prop) (expr : ∀ ω, Node ω → Expr ν (ι ω))
    (root : ∀ ω, Node ω) (child : ∀ ω, Node ω → Bool → Node ω) (label : ∀ ω, Node ω → ι ω ⊕ Op ν)
    (hroot : ∀ ω, used ω (root ω) ∧ expr ω (root ω) = F ω)
    (hchild : ∀ ω n side, used ω n → used ω (child ω n side) ∧ expr ω (child ω n side) = (expr ω n).child side)
    (hlabel : ∀ ω n, used ω n → (expr ω n).label = label ω n) (short : Bounded e fun ω => {n // used ω n})
    (ptime_root : PTime e root) (ptime_child : ∀ side, PTime (ext e Node) fun p => child p.1 p.2 side)
    (ptime_label : PTime (ext e Node) fun p => label p.1 p.2) : Uniform e F :=
  ⟨{ Node := fun ω => {n // used ω n}
     expr := fun ω n => expr ω n.1
     root := fun ω => ⟨root ω, (hroot ω).1⟩
     child := fun ω n side => ⟨child ω n.1 side, (hchild ω n.1 side n.2).1⟩
     expr_root := fun ω => (hroot ω).2
     expr_child := fun ω n side => (hchild ω n.1 side n.2).2
     short := short
     ptime_root := ptime_root
     ptime_child := fun side => (ptime_child side).pull (fun p : Σ ω, {n // used ω n} => ⟨p.1, p.2.1⟩) .self
     ptime_label := (ptime_label.pull (fun p : Σ ω, {n // used ω n} => ⟨p.1, p.2.1⟩) .self).congr fun p => hlabel _ _ p.2.2 }⟩

/-- The names of a descriptor that works under the condition `c`. There are none where the condition fails. -/
abbrev NodeIf {c : Ω → Prop} (D : Descriptor (sub e c) fun p => F p.1) (ω : Ω) : Type :=
  Σ h : {_u : Unit // c ω}, D.Node ⟨ω, h.2⟩

/-- Each branch of a case distinction has to be uniform only where it is taken. -/
theorem branch {c : Ω → Prop} (hc : PDec e c) (yes : Uniform (sub e c) fun p => F p.1)
    (no : Uniform (sub e fun ω => ¬c ω) fun p => F p.1) : Uniform e F := by
  classical
  obtain ⟨⟨A⟩, ⟨B⟩⟩ := And.intro yes no
  have short {c} (D : Descriptor (sub e c) fun p => F p.1) : Bounded e (NodeIf D) :=
    bounded_sigma (δ := fun ω (h : {_u : Unit // c ω}) => D.Node ⟨ω, h.2⟩) (Bounded.const Unit).subtype
      (D.short.pull (fun p : Σ ω, {_u : Unit // c ω} => ⟨p.1, p.2.2⟩) ptree_ext)
  have run {c} (D : Descriptor (sub e c) fun p => F p.1) {g} (h : PTree (ext (sub e c) D.Node) g) :
      PTree (ext (ext e fun ω => NodeIf A ω ⊕ NodeIf B ω) fun p => NodeIf D p.1) fun p => g ⟨⟨p.1.1, p.2.1.2⟩, p.2.2⟩ :=
    h.pull _ (PTree.self.fst.fst.node PTree.self.snd.snd)
  refine intro (fun ω => NodeIf A ω ⊕ NodeIf B ω) (fun _ _ => True)
    (fun ω => Sum.elim (fun n => A.expr ⟨ω, n.1.2⟩ n.2) fun n => B.expr ⟨ω, n.1.2⟩ n.2)
    (fun ω => if h : c ω then .inl ⟨⟨(), h⟩, A.root _⟩ else .inr ⟨⟨(), h⟩, B.root _⟩)
    (fun ω n side => Sum.elim (fun n => .inl ⟨n.1, A.child _ n.2 side⟩) (fun n => .inr ⟨n.1, B.child _ n.2 side⟩) n)
    (fun ω => Sum.elim (fun n => (A.expr ⟨ω, n.1.2⟩ n.2).label) fun n => (B.expr ⟨ω, n.1.2⟩ n.2).label)
    (fun ω => ⟨trivial, ?_⟩) ?_ ?_ ((short A).sum (short B)).subtype ?_ (fun side => ?_) ?_
  · split; exacts [A.expr_root ⟨ω, _⟩, B.expr_root ⟨ω, _⟩]
  · rintro ω (n | n) side _; exacts [⟨trivial, A.expr_child _ n.2 _⟩, ⟨trivial, B.expr_child _ n.2 _⟩]
  · rintro ω (_ | _) _ <;> rfl
  · refine .dite hc (.inl ?_) (.inr ?_)
    exacts [(PTree.const .nil).node A.ptime_root, (PTree.const .nil).node B.ptime_root]
  · refine .sumElim .var (.inl ?_) (.inr ?_)
    exacts [(PTree.const .nil).node (run A (A.ptime_child side)), (PTree.const .nil).node (run B (B.ptime_child side))]
  · exact .sumElim .var (run A A.ptime_label) (run B B.ptime_label)

/-- A name in the substituted formula is a name in the outer formula, or a variable and a name in what replaces it. -/
@[ptime] theorem subst {f : ∀ ω, ι ω → Expr ν (κ ω)} (hF : Uniform e F) (hf : Uniform (ext e ι) fun p => f p.1 p.2) :
    Uniform e fun ω => (F ω).subst (f ω) := by
  obtain ⟨⟨A⟩, ⟨B⟩⟩ := And.intro hF hf
  let Occurs (ω) (i : ι ω) : Prop := ∃ n, (A.expr ω n).label = .inl i
  have occurs : Bounded e fun ω => {i // Occurs ω i} := by
    obtain ⟨b, hb, le⟩ := A.ptime_label.size.exists_forall_le A.short
    refine ⟨b, hb, fun ω ⟨i, n, eq⟩ => le_trans ?_ (le ⟨ω, n⟩)⟩
    simp only [eq]
    exact Nat.le_succ_of_le (Nat.le_add_left ..)
  let enter (ω) (n : A.Node ω) : A.Node ω ⊕ Σ i, B.Node ⟨ω, i⟩ :=
    (A.expr ω n).label.elim (fun i => .inr ⟨i, B.root ⟨ω, i⟩⟩) fun _ => .inl n
  let used (ω) : (A.Node ω ⊕ Σ i, B.Node ⟨ω, i⟩) → Prop := Sum.elim (fun n => ∀ i, A.expr ω n ≠ .var i) fun n => Occurs ω n.1
  let expr (ω) : (A.Node ω ⊕ Σ i, B.Node ⟨ω, i⟩) → Expr ν (κ ω) :=
    Sum.elim (fun n => (A.expr ω n).subst (f ω)) fun n => B.expr ⟨ω, n.1⟩ n.2
  have entered (ω n) : used ω (enter ω n) ∧ expr ω (enter ω n) = (A.expr ω n).subst (f ω) := by
    cases eq : A.expr ω n <;> simp [enter, used, expr, eq, Expr.label, B.expr_root]
    exact ⟨n, congrArg Expr.label eq⟩
  have := A.ptime_root; have := A.ptime_label; have := B.ptime_root; have := B.ptime_label
  refine intro _ used expr (fun ω => enter ω (A.root ω))
    (fun ω n side => n.elim (fun n => enter ω (A.child ω n side)) fun n => .inr ⟨n.1, B.child ⟨ω, n.1⟩ n.2 side⟩)
    (fun ω => Sum.elim (fun n => (A.expr ω n).label.elim (fun _ => .inr .add) fun o => .inr o) fun n => (B.expr ⟨ω, n.1⟩ n.2).label)
    (fun ω => A.expr_root ω ▸ entered ω _) ?_ ?_ ?_ (by dsimp only [enter]; ptime) (fun side => ?_) (by ptime)
  · rintro ω (n | n) side h
    · refine (entered ω _).imp_right fun eq => eq.trans ?_
      rw [A.expr_child]
      exact (Expr.child_subst h _ side).symm
    · exact ⟨h, B.expr_child ..⟩
  · rintro ω (n | n) h
    · cases eq : A.expr ω n <;> first | exact absurd eq (h _) | (simp only [expr, Sum.elim_inl, eq]; rfl)
    · rfl
  · exact (A.short.sum (bounded_sigma (δ := fun ω (i : {i // Occurs ω i}) => B.Node ⟨ω, i.1⟩) occurs
      (B.short.pull (fun p : Σ ω, {i // Occurs ω i} => ⟨p.1, p.2.1⟩) .self))).of_codes
      (fun | _, ⟨.inl n, _⟩ => .inl n | _, ⟨.inr n, h⟩ => .inr ⟨⟨n.1, h⟩, n.2⟩) (by rintro ω ⟨_ | _, _⟩ <;> rfl)
  · have := A.ptime_child side; have := B.ptime_child side
    dsimp only [enter]
    ptime

/-- **Formulas defined by a system of equations are uniform** if the right-hand sides are, and the unknowns have short
names. A node is named by an equation and a node of its right-hand side. -/
theorem of_equations {F : ∀ ω, κ ω → Expr ν (ι ω)} (body : ∀ ω, κ ω → Expr ν (ι ω ⊕ κ ω))
    (eq : ∀ ω a, F ω a = (body ω a).subst (Sum.elim .var (F ω))) (guarded : ∀ ω a a', body ω a ≠ .var (.inr a'))
    (short : Bounded e κ) (h : Uniform (ext e κ) fun p => body p.1 p.2) : Uniform (ext e κ) fun p => F p.1 p.2 := by
  obtain ⟨B⟩ := h
  let enter (ω) (a : κ ω) (n : B.Node ⟨ω, a⟩) : Σ a, B.Node ⟨ω, a⟩ :=
    (B.expr ⟨ω, a⟩ n).label.elim (fun i => i.elim (fun _ => ⟨a, n⟩) fun a' => ⟨a', B.root ⟨ω, a'⟩⟩) fun _ => ⟨a, n⟩
  let used (ω) (n : Σ a, B.Node ⟨ω, a⟩) : Prop := ∀ a', B.expr ⟨ω, n.1⟩ n.2 ≠ .var (.inr a')
  let expr (ω) (n : Σ a, B.Node ⟨ω, a⟩) : Expr ν (ι ω) := (B.expr ⟨ω, n.1⟩ n.2).subst (Sum.elim .var (F ω))
  have rooted (ω a) : used ω ⟨a, B.root _⟩ ∧ expr ω ⟨a, B.root _⟩ = F ω a := by
    simpa only [used, expr, B.expr_root] using ⟨guarded ω a, (eq ω a).symm⟩
  have entered (ω a n) : used ω (enter ω a n) ∧ expr ω (enter ω a n) = expr ω ⟨a, n⟩ := by
    by_cases call : used ω ⟨a, n⟩
    · have : enter ω a n = ⟨a, n⟩ := by
        rcases is : B.expr ⟨ω, a⟩ n with _ | (_ | _) | _ | _ | _ | _ <;>
          first | exact absurd is (call _) | (simp only [enter, is]; rfl)
      rw [this]
      exact ⟨call, rfl⟩
    · obtain ⟨a', is⟩ : ∃ a', B.expr ⟨ω, a⟩ n = .var (.inr a') := by simpa [used] using call
      rw [show enter ω a n = ⟨a', B.root _⟩ by simp only [enter, is]; rfl]
      exact (rooted ω a').imp_right fun eq => eq.trans (by simp only [expr, is]; rfl)
  have := B.ptime_root; have := B.ptime_label
  refine intro (fun p => Σ a, B.Node ⟨p.1, a⟩) (fun p => used p.1) (fun p => expr p.1) (fun p => ⟨p.2, B.root p⟩)
    (fun p n side => enter p.1 n.1 (B.child ⟨p.1, n.1⟩ n.2 side))
    (fun p n => (B.expr ⟨p.1, n.1⟩ n.2).label.elim (fun i => i.elim (fun i => .inl i) fun _ => .inr .add) fun o => .inr o)
    (fun p => rooted p.1 p.2) (fun p n side h => (entered ..).imp_right fun eq => eq.trans ?_) (fun p n h => ?_)
    ((bounded_sigma (δ := fun ω a => B.Node ⟨ω, a⟩) short B.short).pull _ ptree_ext).subtype (PTree.node PTime.var B.ptime_root)
    (fun side => by have := B.ptime_child side; dsimp only [enter]; ptime) (by ptime)
  all_goals rcases is : B.expr ⟨p.1, n.1⟩ n.2 with _ | (_ | _) | _ | _ | _ | _ <;>
    first | exact absurd is (h _) | (simp only [expr, B.expr_child, is]; first | rfl | cases side <;> rfl)

end Uniform

end SizeDepth
