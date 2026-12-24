import GraphIsomorphism.Oracles.Rules

/-! Loops. The price of a loop is the sum of the prices of its rounds. -/

noncomputable section

namespace GraphIsomorphism

open Complexity

variable {α : Type} {O : α → Oracle} {e : α → Tree} {β ι S : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (ι a)]
  [∀ a, Coded (S a)]

/-- A subroutine is run for each member of a list. -/
theorem Computes.listMap {l : ∀ a, List (ι a)} {c : ∀ a, ι a → ℕ} {f : ∀ a, ι a → β a} (hl : PTime e l)
    (h : Computes (fun p => O p.1.1) (sub (ext e ι) fun p => p.2 ∈ l p.1) (fun p => c p.1.1 p.1.2)
      fun p => f p.1.1 p.1.2) :
    Computes O e (fun a => ((l a).map (c a)).sum) fun a => (l a).map (f a) := by
  obtain ⟨A, hA, leads⟩ := h
  have attempts : PTime (withTable O e) fun p => (l p.1).attach.map fun i => A ⟨⟨p.1, i.1⟩, i.2⟩ p.2 :=
    PTime.map (γ := fun p : α × List Tree => Tree ⊕ β p.1) (hl.pull Prod.fst PTree.self.fst).attach
      (hA.pull (fun q : Σ p : α × List Tree, {i // i ∈ l p.1} => (⟨⟨q.1.1, q.2.1⟩, q.2.2⟩, q.1.2))
        ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd))
  refine ⟨fun a asked => gather ((l a).attach.map fun i => A ⟨⟨a, i.1⟩, i.2⟩ asked), ?_, fun a => ?_⟩
  · exact PTime.subst (ι := fun p : α × List Tree => List (Tree ⊕ β p.1)) (f := fun _ l => gather l)
      (by unfold gather; ptime) attempts
  · simpa using Oracle.Leads.gather (O := O a) (β := β a) (c := fun i : {i // i ∈ l a} => c a i.1)
      (r := fun i => f a i.1) (fun i => leads ⟨⟨a, i.1⟩, i.2⟩) (l a).attach

/-- The values with the property `P` have codes of polynomial size. -/
abbrev Small (e : α → Tree) (P : ∀ a, β a → Prop) : Prop := Bounded e fun a => {b // P a b}

theorem Small.imp {P Q : ∀ a, β a → Prop} (h : Small e Q) (imp : ∀ a b, P a b → Q a b) : Small e P :=
  h.of_codes (fun a b => ⟨b.1, imp a _ b.2⟩) fun _ _ => rfl

/-- Something is found for each member of a finite set. The result is a table. -/
theorem Finds.each {s : ∀ a, Finset (ι a)} {c : ∀ a, ι a → ℕ} {P : ∀ a, ι a → β a → Prop} (hs : PTime e s)
    (h : Finds (fun p => O p.1.1) (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => c p.1.1 p.1.2)
      fun p => P p.1.1 p.1.2) :
    Finds O e (fun a => ∑ i ∈ s a, c a i) fun a (table : {i // i ∈ s a} → β a) => ∀ i, P a i.1 (table i) := by
  obtain ⟨f, hf, spec⟩ := h
  refine ⟨fun a i => f ⟨⟨a, i.1⟩, i.2⟩, ?_, fun a i => spec ⟨⟨a, i.1⟩, i.2⟩⟩
  have entries := Computes.listMap (O := O) (c := fun a i => c a i.1) (l := fun a => allOf {i // i ∈ s a})
    (f := fun a i => (⟨i, f ⟨⟨a, i.1⟩, i.2⟩⟩ : Σ _ : {i // i ∈ s a}, β a)) (Listed.coeFinset hs)
    ((hf.pull (fun p : With fun a i => i ∈ allOf {i // i ∈ s a} => ⟨⟨p.1.1, p.1.2.1⟩, p.1.2.2⟩) .self).seq
      (c' := fun _ => 0) (PTime.computes (PTree.self.fst.snd.node PTree.self.snd)))
  refine .recode (entries.mono fun a => ?_) fun _ => rfl
  rw [allOf_eq, sum_map_sorted, Finset.sum_coe_sort]

/-- A loop with an invariant. Each round either finishes, or leads to a state of lower `rank`. Every state holds enough
`credit` to pay for its round and for the credit of the next state. -/
theorem Finds.loop {P : ∀ a, β a → Prop} (Inv : ∀ a, S a → Prop) (rank credit : ∀ a, S a → ℕ) (start : ∀ a, S a)
    (cost : With Inv → ℕ) (small : Small e Inv) (hstart : PTime e start) (inv : ∀ a, Inv a (start a))
    (short : PBound e fun a => rank a (start a)) (afford : ∀ p, cost p ≤ credit p.1.1 p.1.2)
    (round : Finds (fun p => O p.1.1) (sub (ext e S) fun p => Inv p.1 p.2) cost fun p =>
      Sum.elim (fun s => Inv p.1.1 s ∧ rank p.1.1 s < rank p.1.1 p.1.2 ∧ cost p + credit p.1.1 s ≤ credit p.1.1 p.1.2)
        (P p.1.1)) :
    Finds O e (fun a => credit a (start a)) P := by
  obtain ⟨f, hf, spec⟩ := round
  obtain ⟨n, hn, le⟩ := short.exists_ptime
  let T (a : α) := {s // Inv a s}
  have ex (p : With Inv) : ∃ r : T p.1.1 ⊕ β p.1.1, f p = r.map Subtype.val id := by
    have := spec p
    cases eq : f p with
    | inl s => exact ⟨.inl ⟨s, (eq ▸ this).1⟩, rfl⟩
    | inr b => exact ⟨.inr b, rfl⟩
  choose g eq using ex
  obtain ⟨A, hA, leads⟩ := hf.recode (g := g) fun p => by rw [eq]; cases g p <;> rfl
  -- With the answers at hand, run the rounds until one of them finishes or lacks an answer.
  let run (p : α × List Tree) (s : T p.1) : Tree ⊕ T p.1 ⊕ β p.1 := A ⟨⟨p.1, s.1⟩, s.2⟩ p.2
  let next (p : α × List Tree) (s : T p.1) : T p.1 :=
    (run p s).elim (fun _ => s) fun r => r.elim (fun s' => s') fun _ => s
  let last (p : α × List Tree) (s : T p.1) : Tree ⊕ β p.1 :=
    (run p s).elim (fun q => .inl q) fun r => r.elim (fun _ => .inl .nil) fun b => .inr b
  have hrun : PTime (ext (withTable O e) fun p => T p.1) fun q => run q.1 q.2 :=
    hA.pull (fun q : Σ p : α × List Tree, T p.1 => (⟨⟨q.1.1, q.2.1⟩, q.2.2⟩, q.1.2))
      ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)
  have ends (a : α) (n : ℕ) : ∀ s : T a, rank a s.1 < n →
      ∃ b, P a b ∧ (O a).Leads (credit a s.1) (fun asked => last (a, asked) ((next (a, asked))^[n] s)) b := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro s lt
      have h : (O a).Leads (β := T a ⊕ β a) (cost ⟨⟨a, s.1⟩, s.2⟩) (fun asked => run (a, asked) s)
          (g ⟨⟨a, s.1⟩, s.2⟩) :=
        leads ⟨⟨a, s.1⟩, s.2⟩
      have spec := spec ⟨⟨a, s.1⟩, s.2⟩
      have stop (asked q) (h : run (a, asked) s = .inl q) : last (a, asked) ((next (a, asked))^[n + 1] s) = .inl q := by
        rw [Function.iterate_fixed (by simp only [next, h, Sum.elim_inl])]
        simp only [last, h, Sum.elim_inl]
      rw [eq] at spec
      generalize g ⟨⟨a, s.1⟩, s.2⟩ = r at h spec
      obtain s' | b := r
      · obtain ⟨b, hb, rest⟩ := ih s' (Nat.lt_of_lt_of_le spec.2.1 (Nat.le_of_lt_succ lt))
        refine ⟨b, hb, (h.trans rest stop fun asked h => ?_).mono spec.2.2⟩
        rw [Function.iterate_succ_apply, show next (a, asked) s = s' by simp only [next, h, Sum.elim_inr, Sum.elim_inl]]
      · refine ⟨b, spec, (h.trans (c' := 0) .done stop fun asked h => ?_).mono (afford ⟨⟨a, s.1⟩, s.2⟩)⟩
        rw [Function.iterate_fixed (by simp only [next, h, Sum.elim_inr])]
        simp only [last, h, Sum.elim_inr]
  choose b hb leads using fun a => ends a (n a + 1) ⟨start a, inv a⟩ (Nat.lt_succ_of_le (le a))
  refine ⟨b, ⟨_, ?_, leads⟩, hb⟩
  have hnext : PTime (ext (withTable O e) fun p => T p.1) fun q => next q.1 q.2 := hrun.sumElim (by ptime) (by ptime)
  have hlast : PTime (ext (withTable O e) fun p => T p.1) fun q => last q.1 q.2 := hrun.sumElim (by ptime) (by ptime)
  have first : PTime (withTable O e) fun p => (⟨start p.1, inv p.1⟩ : T p.1) :=
    PTree.pull hstart Prod.fst PTree.self.fst
  exact PTime.subst (f := last) hlast (.iterate (f := next) (Bounded.pull small Prod.fst PTree.self.fst) hnext
    (hn.succ.pull Prod.fst PTree.self.fst) first)

/-- A loop whose rounds all have the same price. -/
theorem Finds.repeat {P : ∀ a, β a → Prop} {c : α → ℕ} (Inv : ∀ a, S a → Prop) (rank : ∀ a, S a → ℕ) (start : ∀ a, S a)
    (small : Small e Inv) (hstart : PTime e start) (inv : ∀ a, Inv a (start a))
    (short : PBound e fun a => rank a (start a))
    (round : Finds (fun p => O p.1.1) (sub (ext e S) fun p => Inv p.1 p.2) (fun p => c p.1.1) fun p =>
      Sum.elim (fun s => Inv p.1.1 s ∧ rank p.1.1 s < rank p.1.1 p.1.2) (P p.1.1)) :
    Finds O e (fun a => (rank a (start a) + 1) * c a) P := by
  refine .loop Inv rank (fun a s => (rank a s + 1) * c a) start (fun p => c p.1.1) small hstart inv short
    (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (round.imp ?_)
  rintro p (s | b) h
  · refine ⟨h.1, h.2, ?_⟩
    rw [Nat.add_comm, Nat.succ_mul (rank _ p.1.2)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h.2) _
  · exact h

end GraphIsomorphism
