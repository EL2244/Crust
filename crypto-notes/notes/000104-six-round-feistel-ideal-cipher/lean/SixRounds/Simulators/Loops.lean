import SixRounds.Simulators.Efficient

/-!
# Two forms of loops with an oracle

These rules give polynomial time for the two kinds of recursion that the simulators use: on a list, and on a number of turns
with an early exit.
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

universe u
variable {α : Type u} {e : α → Tree} {X Y β σ : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (β a)]
  [∀ a, Coded (σ a)]

theorem bounded_of_smallIf {P : ∀ a, β a → Prop} (h : SmallIf e P) : Bounded e fun a => {x // P a x} :=
  let ⟨b, hb, le⟩ := h
  ⟨b, hb, fun a x => le a x.1 x.2⟩

theorem smallIf_sublist {l : ∀ a, List (β a)} (h : PTime e l) : SmallIf e fun a (s : List (β a)) => s.Sublist (l a) :=
  ⟨_, h.size, fun _ _ => size_enc_le_of_sublist⟩

variable [∀ a, Nonempty (Y a)]

/-- Recursion on a list, in which the tail is dealt with first. -/
theorem PQuery.listRec {A : ∀ a, List (σ a) → QueryAlg (X a) (Y a) (β a)} {l : ∀ a, List (σ a)}
    (body : ∀ a, σ a → β a → QueryAlg (X a) (Y a) (β a)) (h : ∀ a x s, A a (x :: s) = (A a s).bind (body a x))
    (hl : PTime e l) (start : PQuery e fun a => A a [])
    (hbody : PQuery (ext e fun a => σ a × β a) fun p => body p.1 p.2.1 p.2.2) (hX : Bounded e X) (hβ : Bounded e β) :
    PQuery e fun a => A a (l a) := by
  obtain ⟨b, hb, le⟩ := hβ
  refine (PQuery.recurrence (A := fun a i => A a ((l a).reverse.take i).reverse) (n := fun a => (l a).reverse.length)
    (body := fun a i s => (l a).reverse[i]?.elim (.ret s) fun x => body a x s) (fun a i hi => ?_) hl.reverse.length start
    (by ptime) hX hb fun a _ _ _ => le a _).congr fun a => by rw [List.take_length, List.reverse_reverse]
  rw [← List.take_append_getElem hi, List.reverse_concat, h, List.getElem?_eq_getElem hi]
  rfl

/-- A loop with at most `n` turns. The body returns the next state or the result, and `Inv a i` holds of the state after `i`
turns. -/
theorem PQuery.loop {L : ∀ a, ℕ → σ a → QueryAlg (X a) (Y a) (β a)} {n : α → ℕ} {s : ∀ a, σ a}
    (body : ∀ a, σ a → QueryAlg (X a) (Y a) (σ a ⊕ β a)) (Inv : ∀ a, ℕ → σ a → Prop)
    (h : ∀ a m s, L a (m + 1) s = (body a s).bind (Sum.elim (L a m) .ret)) (first : ∀ a, Inv a 0 (s a))
    (next : ∀ a i s s' f, Inv a i s → (body a s).run f = .inl s' → Inv a (i + 1) s')
    (small : SmallIf e fun a s => ∃ i ≤ n a, Inv a i s) (hn : PTime e n) (hs : PTime e s)
    (hbody : PQuery (ext e σ) fun p => body p.1 p.2) (last : PQuery (ext e σ) fun p => L p.1 0 p.2) :
    PQuery e fun a => L a (n a) (s a) := by
  -- Follow the loop as long as it goes on. The flag says that it has ended or is waiting for an answer.
  let turn (p : Σ a, List (X a × Y a)) (t : Bool × σ p.1) : Bool × σ p.1 :=
    ((replay p.2 (body p.1 t.2)).getRight?.bind Sum.getLeft?).elim (true, t.2) fun s' => (t.1, s')
  have cases (p) (s : σ p.1) : (∃ s', replay p.2 (body p.1 s) = .inr (.inl s') ∧ ∀ b, turn p (b, s) = (b, s')) ∨
      (∀ m, replay p.2 (L p.1 (m + 1) s) = replay p.2 (L p.1 (0 + 1) s)) ∧ ∀ b, turn p (b, s) = (true, s) := by
    simp only [turn, h, replay_bind]
    rcases replay p.2 (body p.1 s) with x | s' | b <;> simp
  have inv (p i) : ∃ j ≤ i, Inv p.1 j ((turn p)^[i] (false, s p.1)).2 := by
    induction i with
    | zero => exact ⟨0, le_rfl, first _⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (turn p)^[i] (false, s p.1) = t at ih
      obtain ⟨j, hj, ih⟩ := ih
      obtain ⟨s', goes, eq⟩ | ⟨-, eq⟩ := cases p t.2 <;> rw [show turn p t = _ from eq t.1]
      · obtain ⟨f, hf⟩ := exists_run_of_replay goes
        exact ⟨j + 1, by omega, next _ _ _ _ f ih hf⟩
      · exact ⟨j, by omega, ih⟩
  have final : PTime (ext e fun a => List (X a × Y a)) fun p => (turn p)^[n p.1] (false, s p.1) := by
    obtain ⟨b, hb, le⟩ := (SmallIf.of_bounded (P := fun _ _ => True) (Bounded.const Bool)).prod small
    refine .iterate_of_small ?_ hn.weaken ((PTime.const false).pair hs.weaken) (hb.pull _ ptree_ext) fun p i hi =>
      le p.1 _ ⟨trivial, (inv p i).imp fun j hj => ⟨hj.1.trans hi, hj.2⟩⟩
    unfold PQuery at hbody
    simp only [turn]
    ptime
  have finish : PQuery (ext e fun a => Bool × σ a) fun p =>
      if p.2.1 = true then L p.1 (0 + 1) p.2.2 else L p.1 0 p.2.2 := by
    simp only [h]
    ptime
  refine (PTime.subst (f := fun (p : Σ a, List (X a × Y a)) (t : Bool × σ p.1) =>
    replay p.2 (if t.1 = true then L p.1 (0 + 1) t.2 else L p.1 0 t.2))
    (swap (k := fun a (t : Bool × σ a) => if t.1 = true then L a (0 + 1) t.2 else L a 0 t.2) finish) final).congr fun p => ?_
  dsimp only
  generalize s p.1 = s
  induction n p.1 generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨s', goes, eq⟩ | ⟨stops, eq⟩ := cases p s
    · rw [eq, ← ih, h, replay_bind, goes]
      rfl
    · rw [eq, Function.iterate_fixed (eq true), stops]
      rfl

end SixRounds
