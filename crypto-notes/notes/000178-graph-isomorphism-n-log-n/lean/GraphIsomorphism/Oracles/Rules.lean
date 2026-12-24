import GraphIsomorphism.Oracles.Attempts

/-! One step after another, and case distinctions. The prices of consecutive steps add. -/

noncomputable section

namespace GraphIsomorphism

open Complexity

variable {α α' : Type} {O O' : α → Oracle} {e : α → Tree} {e' : α' → Tree} {β γ δ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (δ a)] {c c' : α → ℕ} {f f' : ∀ a, β a} {P P' : ∀ a, β a → Prop} {Q : ∀ a, γ a → Prop}

theorem _root_.Complexity.PTime.computes (h : PTime e f) : Computes O e c f :=
  ⟨fun a _ => .inr (f a), (h.pull Prod.fst PTree.self.fst).inr, fun _ => .done⟩

/-- Without an oracle, the price is irrelevant and the time is polynomial. -/
theorem Computes.ptime (h : Computes (fun _ => .silent) e c f) : PTime e f := by
  obtain ⟨A, hA, leads⟩ := h
  have empty : PTime e fun a => A a [] := hA.pull (fun a => (a, [])) (PTree.self.node (.const .nil))
  refine .of_some (empty.getRight?.congr fun a => ?_)
  obtain ⟨s, ok, -, h⟩ := leads a
  obtain h | ⟨q, mem, -⟩ := h []
  · rw [h]; rfl
  · exact (ok q mem).elim

theorem Computes.mono (h : Computes O e c f) (le : ∀ a, c a ≤ c' a) : Computes O e c' f :=
  Exists.imp (fun _ h => ⟨h.1, fun a => (h.2 a).mono (le a)⟩) h

theorem Computes.congr (h : Computes O e c f) (eq : ∀ a, f' a = f a) : Computes O e c f' :=
  (funext eq : f' = f) ▸ h

/-- Calling a subroutine on a computed input. -/
theorem Computes.pull (h : Computes O e c f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Computes (fun a => O (φ a)) e' (fun a => c (φ a)) fun a => f (φ a) :=
  let ⟨A, hA, leads⟩ := h
  ⟨fun a => A (φ a), hA.pull (fun p : α' × List Tree => (φ p.1, p.2))
    ((hφ.pull Prod.fst PTree.self.fst).node PTree.self.snd), fun a => leads (φ a)⟩

/-- An oracle may be replaced by one that answers more. -/
theorem Computes.extend (h : Computes O e c f) (ext : ∀ a, (O' a).Extends (O a)) : Computes O' e c f := by
  obtain ⟨A, hA, leads⟩ := h
  let untag (asked : List Tree) := (asked.filter fun q => q = .node .nil q.snd).map Tree.snd
  have table : PTime (withTable O' e) fun p => (O' p.1).table p.2 := PTree.self.snd
  have question : PTime (Complexity.ext (withTable O' e) fun _ => Tree × Tree) fun p => p.2.1.snd :=
    PTree.self.snd.fst.snd
  have tagged : PTime (Complexity.ext (withTable O' e) fun _ => Tree × Tree) fun p => (.node .nil p.2.1.snd : Tree) :=
    (PTree.const .nil).node question
  have old : PTime (withTable O' e) fun p => (O p.1).table (untag p.2) :=
    ((table.filter (p := fun _ r => r.1 = .node .nil r.1.snd) (.decide (.eq PTime.var.fst tagged))).map
      (f := fun _ r => (r.1.snd, r.2)) (question.pair PTime.var.snd)).congr fun p => by
      simp only [Oracle.table, untag, List.filter_map, List.map_map]
      refine List.map_congr_left fun q hq => Prod.ext rfl ?_
      exact (ext p.1 q.snd).2.1.symm.trans (congrArg _ (of_decide_eq_true (List.mem_filter.1 hq).2).symm)
  refine ⟨fun a asked => (A a (untag asked)).elim (fun q => .inl (.node .nil q)) .inr, ?_, fun a => ?_⟩
  · have tag : PTime (Complexity.ext (withTable O' e) fun _ => Tree) fun p => (.node .nil p.2 : Tree) :=
      (PTree.const .nil).node PTree.self.snd
    have first : PTime (withTable O' e) fun p => A p.1 (untag p.2) :=
      hA.pull (fun p : α × List Tree => (p.1, untag p.2)) (PTree.self.fst.node old)
    refine first.sumElim ?_ ?_
    exacts [tag.inl, .inr .var]
  obtain ⟨s, ok, le, h⟩ := leads a
  refine ⟨s.image (.node .nil), ?_, ?_, fun asked => ?_⟩
  · simpa using fun q hq => (ext a q).1 (ok q hq)
  · rw [Finset.sum_image fun _ _ _ _ h => (Complexity.Tree.node.inj h).2]
    exact (Finset.sum_congr rfl fun q _ => (ext a q).2.2).trans_le le
  · obtain h | ⟨q, mem, new, h⟩ := h (untag asked)
    · exact .inl (by simp [h])
    · refine .inr ⟨_, Finset.mem_image_of_mem _ mem, fun mem => new ?_, by simp [h]⟩
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, decide_eq_true rfl⟩, rfl⟩

/-- Once a value has been computed, it may be counted as part of the input. -/
theorem Computes.seq {g : ∀ a, γ a} (hf : Computes O e c f) (hg : Computes O (fun a => .node (e a) (enc (f a))) c' g) :
    Computes O e (fun a => c a + c' a) g := by
  obtain ⟨A, hA, leads⟩ := hf
  obtain ⟨B, hB, leads'⟩ := hg
  refine ⟨fun a asked => if _ : (A a asked).getLeft? = none then B a asked else .inl ((A a asked).getLeft?.getD .nil),
    ?_, fun a => (leads a).trans (leads' a) (fun _ _ h => by simp [h]) fun _ h => by simp [h]⟩
  have value : PTime (sub (withTable O e) fun p => (A p.1 p.2).getLeft? = none) fun p => f p.1.1 :=
    .of_some (hA.restrict.getRight?.congr fun p => by rw [(leads _).eq_inr p.2]; rfl)
  exact .dite (.eq hA.getLeft? .none) (hB.pull Subtype.val ((PTree.self.fst.node value).node PTree.self.snd))
    (hA.restrict.getLeft?.optionGetD (.const _)).inl

theorem Computes.map {g : ∀ a, β a → γ a} (hf : Computes O e c f) (hg : PTime (ext e β) fun p => g p.1 p.2) :
    Computes O e c fun a => g a (f a) :=
  hf.seq (c' := fun _ => 0) (hg.pull (fun a => ⟨a, f a⟩) .self).computes

/-- The rest of the work needs no oracle. -/
theorem Computes.finish {g : ∀ a, γ a} (h : Computes O e c f)
    (rest : ∀ e' : α → Tree, PTree e' e → PTime e' f → PTime e' g) : Computes O e c g :=
  h.seq (c' := fun _ => 0) (rest (fun a => .node (e a) (enc (f a))) PTree.self.fst PTree.self.snd).computes

theorem Computes.recode {g : ∀ a, γ a} (h : Computes O e c f) (same : ∀ a, enc (g a) = enc (f a)) : Computes O e c g :=
  h.seq (c' := fun _ => 0) (PTime.computes (PTree.self.snd.congr same))

theorem Computes.pair {g : ∀ a, γ a} (hf : Computes O e c f) (hg : Computes O e c' g) :
    Computes O e (fun a => c a + c' a) fun a => (f a, g a) :=
  hf.seq ((hg.pull id PTree.self.fst).map (g := fun a b => (f a, b)) (PTime.pair PTree.self.fst.snd .var))

/-- A case distinction. Only the branch that is taken is paid for. -/
theorem Computes.branch (test : α → Prop) (h : PDec e test)
    (yes : Computes (fun p => O p.1) (sub e test) (fun p => c p.1) fun p => f p.1)
    (no : Computes (fun p => O p.1) (sub e fun a => ¬test a) (fun p => c p.1) fun p => f p.1) : Computes O e c f := by
  classical
  obtain ⟨A, hA, leads⟩ := yes
  obtain ⟨B, hB, leads'⟩ := no
  refine ⟨fun a asked => if h : test a then A ⟨a, h⟩ asked else B ⟨a, h⟩ asked, ?_, fun a => ?_⟩
  · exact .dite (h.pull Prod.fst PTree.self.fst)
      (hA.pull (fun p : {p : α × List Tree // test p.1} => (⟨p.1.1, p.2⟩, p.1.2)) .self)
      (hB.pull (fun p : {p : α × List Tree // ¬test p.1} => (⟨p.1.1, p.2⟩, p.1.2)) .self)
  · by_cases h : test a
    · simpa [h] using leads ⟨a, h⟩
    · simpa [h] using leads' ⟨a, h⟩

theorem Computes.finds (h : Computes O e c f) (hP : ∀ a, P a (f a)) : Finds O e c P := ⟨f, h, hP⟩

theorem Finds.computes (h : Finds O e c P) (unique : ∀ a b, P a b → b = f a) : Computes O e c f :=
  let ⟨_, h, hP⟩ := h
  h.congr fun a => (unique a _ (hP a)).symm

theorem Finds.mono (h : Finds O e c P) (le : ∀ a, c a ≤ c' a) : Finds O e c' P :=
  Exists.imp (fun _ h => ⟨h.1.mono le, h.2⟩) h

theorem Finds.imp (h : Finds O e c P) (imp : ∀ a b, P a b → P' a b) : Finds O e c P' :=
  Exists.imp (fun _ h => ⟨h.1, fun a => imp a _ (h.2 a)⟩) h

theorem Finds.map {g : ∀ a, β a → γ a} (h : Finds O e c P) (hg : PTime (ext e β) fun p => g p.1 p.2)
    (imp : ∀ a b, P a b → Q a (g a b)) : Finds O e c Q :=
  let ⟨_, h, hP⟩ := h
  ⟨_, h.map hg, fun a => imp a _ (hP a)⟩

theorem Finds.pull (h : Finds O e c P) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Finds (fun a => O (φ a)) e' (fun a => c (φ a)) fun a => P (φ a) :=
  let ⟨_, h, hP⟩ := h
  ⟨_, h.pull φ hφ, fun a => hP (φ a)⟩

/-- Find something with the property `P`, and go on from there. -/
theorem Finds.bind (h : Finds O e c P)
    (next : Finds (fun p => O p.1.1) (sub (ext e β) fun p => P p.1 p.2) (fun p => c' p.1.1) fun p => Q p.1.1) :
    Finds O e (fun a => c a + c' a) Q :=
  let ⟨f, hf, hP⟩ := h
  let ⟨g, hg, hQ⟩ := next
  ⟨fun a => g ⟨⟨a, f a⟩, hP a⟩, hf.seq (hg.pull (fun a => ⟨⟨a, f a⟩, hP a⟩) .self), fun a => hQ ⟨⟨a, f a⟩, hP a⟩⟩

/-- The same, when the end result is a given value. -/
theorem Finds.andThen {g : ∀ a, γ a} (h : Finds O e c P)
    (next : Computes (fun p => O p.1.1) (sub (ext e β) fun p => P p.1 p.2) (fun p => c' p.1.1) fun p => g p.1.1) :
    Computes O e (fun a => c a + c' a) g :=
  let ⟨f, hf, hP⟩ := h
  hf.seq (next.pull (fun a => ⟨⟨a, f a⟩, hP a⟩) .self)

/-- What has been found is turned into the result in polynomial time. -/
theorem Finds.finish (h : Finds O e c P) (g : ∀ a, β a → γ a)
    (hg : PTime (sub (ext e β) fun p => P p.1 p.2) fun p => g p.1.1 p.1.2) (spec : ∀ a b, P a b → Q a (g a b)) :
    Finds O e c Q :=
  h.bind (c' := fun _ => 0) (hg.computes.finds fun p => spec _ _ p.2)

theorem Finds.branch (test : α → Prop) (h : PDec e test)
    (yes : Finds (fun p => O p.1) (sub e test) (fun p => c p.1) fun p => P p.1)
    (no : Finds (fun p => O p.1) (sub e fun a => ¬test a) (fun p => c p.1) fun p => P p.1) : Finds O e c P := by
  classical
  obtain ⟨f, hf, hP⟩ := yes
  obtain ⟨g, hg, hP'⟩ := no
  refine ⟨fun a => if h : test a then f ⟨a, h⟩ else g ⟨a, h⟩,
    .branch test h (hf.congr fun p => dite_eq_left p.2) (hg.congr fun p => dite_eq_right p.2), fun a => ?_⟩
  dsimp only
  split
  exacts [hP ⟨a, _⟩, hP' ⟨a, _⟩]

/-- Find one of two things, and go on accordingly. -/
theorem Finds.cases {R : ∀ a, δ a → Prop} (h : Finds O e c fun a => Sum.elim (P a) (Q a))
    (left : Finds (fun p => O p.1.1) (sub (ext e β) fun p => P p.1 p.2) (fun p => c' p.1.1) fun p => R p.1.1)
    (right : Finds (fun p => O p.1.1) (sub (ext e γ) fun p => Q p.1 p.2) (fun p => c' p.1.1) fun p => R p.1.1) :
    Finds O e (fun a => c a + c' a) R := by
  obtain ⟨f, hf, spec⟩ := h
  suffices Finds O (fun a => .node (e a) (enc (f a))) c' R from this.elim fun g hg => ⟨g, hf.seq hg.1, hg.2⟩
  have value : PTime (fun a => .node (e a) (enc (f a))) f := PTree.self.snd
  refine .branch (fun a => (f a).getRight? = none) (.eq value.getRight? .none) ?_ ?_
  · have ex (p : {a // (f a).getRight? = none}) : ∃ b, (f p.1).getLeft? = some b ∧ P p.1 b := by
      obtain ⟨a, h⟩ := p
      have := spec a
      dsimp only
      generalize f a = r at h this
      cases r
      exacts [⟨_, rfl, this⟩, nomatch h]
    choose b eq hb using ex
    exact left.pull (fun p => ⟨⟨p.1, b p⟩, hb p⟩)
      (PTree.self.fst.node (PTime.of_some (f := b) (value.restrict.getLeft?.congr fun p => (eq p).symm)))
  · have ex (p : {a // ¬(f a).getRight? = none}) : ∃ b, (f p.1).getRight? = some b ∧ Q p.1 b := by
      obtain ⟨a, h⟩ := p
      have := spec a
      dsimp only
      generalize f a = r at h this
      cases r
      exacts [absurd rfl h, ⟨_, rfl, this⟩]
    choose b eq hb using ex
    exact right.pull (fun p => ⟨⟨p.1, b p⟩, hb p⟩)
      (PTree.self.fst.node (PTime.of_some (f := b) (value.restrict.getRight?.congr fun p => (eq p).symm)))

/-- Find one of two things, and compute the result from either. -/
theorem Finds.either {g : ∀ a, δ a} (h : Finds O e c fun a => Sum.elim (P a) (Q a))
    (left : Computes (fun p => O p.1.1) (sub (ext e β) fun p => P p.1 p.2) (fun p => c' p.1.1) fun p => g p.1.1)
    (right : Computes (fun p => O p.1.1) (sub (ext e γ) fun p => Q p.1 p.2) (fun p => c' p.1.1) fun p => g p.1.1) :
    Computes O e (fun a => c a + c' a) g :=
  (h.cases (R := fun a r => r = g a) ⟨_, left, fun _ => rfl⟩ ⟨_, right, fun _ => rfl⟩).computes fun _ _ h => h

/-- Shows that the input of a subroutine can be computed. -/
macro "input" : tactic => `(tactic| polytime [PTree.self, PTree.ext_mk, PTree.sub_mk])

end GraphIsomorphism
