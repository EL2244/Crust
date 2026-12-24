import Shared.Cryptography.Definitions.Indifferentiability
import Shared.Cryptography.Ideal.Distinguishing

/-!
# What indifferentiability gives

Every primitive is indifferentiable from itself. An indifferentiable construction is indistinguishable from the ideal
function, and it can replace that function in a game (the composition theorem of Maurer, Renner and Holenstein).
-/

noncomputable section
namespace Cryptography
open QueryAlg

variable {Q R X Y α β : Type} {n : ℕ}

/-! ## Using one of two oracles

An answer from the wrong oracle never occurs, and is read as an arbitrary one. -/

/-- Send all queries to the first oracle. -/
def QueryAlg.onLeft [Nonempty Y] : QueryAlg X Y α → QueryAlg (X ⊕ Q) (Y ⊕ R) α
  | ret a => ret a
  | ask x k => ask (.inl x) fun a => (k (a.elim id fun _ => Classical.arbitrary Y)).onLeft

/-- Send all queries to the second oracle. -/
def QueryAlg.onRight [Nonempty R] : QueryAlg Q R α → QueryAlg (X ⊕ Q) (Y ⊕ R) α
  | ret a => ret a
  | ask q k => ask (.inr q) fun a => (k (a.elim (fun _ => Classical.arbitrary R) id)).onRight

namespace QueryAlg
variable {f : X → Y} {p : Q → R}

@[simp] theorem run_onLeft [Nonempty Y] (A : QueryAlg X Y α) : A.onLeft.run (Sum.map f p) = A.run f := by
  induction A <;> simp [onLeft, *]
@[simp] theorem run_onRight [Nonempty R] (A : QueryAlg Q R α) : A.onRight.run (Sum.map f p) = A.run p := by
  induction A <;> simp [onRight, *]
@[simp] theorem asked_onLeft [Nonempty Y] (A : QueryAlg X Y α) : A.onLeft.asked (Sum.map f p) = (A.asked f).map .inl := by
  induction A <;> simp [onLeft, *]
@[simp] theorem asked_onRight [Nonempty R] (A : QueryAlg Q R α) : A.onRight.asked (Sum.map f p) = (A.asked p).map .inr := by
  induction A <;> simp [onRight, *]

protected theorem AtMost.onLeft [Nonempty Y] {A : QueryAlg X Y α} (h : A.AtMost n) :
    (A.onLeft : QueryAlg (X ⊕ Q) (Y ⊕ R) α).AtMost n := by
  induction A generalizing n with
  | ret a => exact atMost_ret a
  | ask x k ih =>
    obtain _ | n := n
    · simp at h
    exact atMost_ask_succ.2 fun _ => ih _ (atMost_ask_succ.1 h _)

protected theorem AtMost.onRight [Nonempty R] {A : QueryAlg Q R α} (h : A.AtMost n) :
    (A.onRight : QueryAlg (X ⊕ Q) (Y ⊕ R) α).AtMost n := by
  induction A generalizing n with
  | ret a => exact atMost_ret a
  | ask x k ih =>
    obtain _ | n := n
    · simp at h
    exact atMost_ask_succ.2 fun _ => ih _ (atMost_ask_succ.1 h _)

end QueryAlg

namespace Simulator
variable (S : Simulator Q R X Y) {f : X → Y}

/-- Run `A` with the simulator in place of its oracle, and also return the simulator's last state. -/
def wrap : QueryAlg Q R α → S.State → QueryAlg X Y (α × S.State)
  | .ret a, s => .ret (a, s)
  | .ask q k, s => (S.step s q).bind fun p => wrap (k p.1) p.2

theorem run_onLeft_bind [Nonempty Y] (A : QueryAlg X Y α) (k : α → QueryAlg (X ⊕ Q) (Y ⊕ R) β) (s : S.State) :
    S.run f (A.onLeft.bind k) s = S.run f (k (A.run f)) s := by
  induction A <;> simp [onLeft, run, *]

theorem queries_onLeft_bind [Nonempty Y] (A : QueryAlg X Y α) (k : α → QueryAlg (X ⊕ Q) (Y ⊕ R) β) (s : S.State) :
    S.queries f (A.onLeft.bind k) s = S.queries f (k (A.run f)) s := by
  induction A <;> simp [onLeft, queries, *]

theorem run_onRight_bind [Nonempty R] (A : QueryAlg Q R α) (k : α → QueryAlg (X ⊕ Q) (Y ⊕ R) β) (s : S.State) :
    S.run f (A.onRight.bind k) s = S.run f (k ((S.wrap A s).run f).1) ((S.wrap A s).run f).2 := by
  induction A generalizing s <;> simp [onRight, run, wrap, *]

theorem queries_onRight_bind [Nonempty R] (A : QueryAlg Q R α) (k : α → QueryAlg (X ⊕ Q) (Y ⊕ R) β) (s : S.State) :
    S.queries f (A.onRight.bind k) s =
      ((S.wrap A s).asked f).length + S.queries f (k ((S.wrap A s).run f).1) ((S.wrap A s).run f).2 := by
  induction A generalizing s <;> simp [onRight, queries, wrap, add_assoc, *]

/-- A bound for each call bounds the total. -/
theorem queries_le {c : ℕ} (h : ∀ s q, (S.step s q).AtMost c) {D : QueryAlg (X ⊕ Q) (Y ⊕ R) α} (hD : D.AtMost n)
    (s : S.State) : S.queries f D s ≤ n * c := by
  induction D generalizing n s with
  | ret a => exact Nat.zero_le _
  | ask q k ih =>
    obtain _ | n := n
    · simp at hD
    rw [Nat.succ_mul, add_comm]
    obtain x | q := q
    · exact (ih _ (atMost_ask_succ.1 hD _) s).trans (Nat.le_add_left _ _)
    · exact Nat.add_le_add ((h s q).length_le f) (ih _ (atMost_ask_succ.1 hD _) _)

/-- The simulator that passes every query on. -/
abbrev forward (X Y : Type) : Simulator X Y X Y := ⟨Unit, Law.pure (), fun _ x => .ask x fun y => .ret (y, ())⟩

theorem run_forward (D : QueryAlg (X ⊕ X) (Y ⊕ Y) α) (s : Unit) : (forward X Y).run f D s = D.run (Sum.map f f) := by
  induction D with
  | ret a => rfl
  | ask q k ih => cases q <;> exact ih _

end Simulator

namespace Indifferentiable
variable {C : (Q → R) → X → Y} {primitive : Law (Q → R)} {ideal : Law (X → Y)} {q q' qS qS' : ℕ} {ε δ : ℝ}

theorem refl (μ : Law (X → Y)) (q : ℕ) : Indifferentiable id μ μ q q 0 := by
  refine ⟨.forward X Y, fun D hD => ⟨fun f _ s _ => ?_, ?_⟩⟩
  · simpa using (Simulator.forward X Y).queries_le (c := 1) (f := f) (by simp) hD s
  · simp only [Simulator.advantage, Simulator.run_forward]
    exact (abs_eq_zero.2 (sub_self _)).le

theorem mono (h : Indifferentiable C primitive ideal q qS ε) (hq : q' ≤ q) (hS : qS ≤ qS') (hε : ε ≤ δ) :
    Indifferentiable C primitive ideal q' qS' δ :=
  h.imp fun _ h D hD => ⟨fun f hf s hs => ((h D (hD.mono hq)).1 f hf s hs).trans hS, (h D (hD.mono hq)).2.trans hε⟩

/-- Without access to the primitive, the construction looks like the ideal function. -/
theorem queryIndist [Nonempty Y] (h : Indifferentiable C primitive ideal q qS ε) :
    QueryIndist q ε (primitive.map C) ideal := by
  obtain ⟨S, h⟩ := h
  intro D hD
  have ignores f s : S.run f D.onLeft s = D.run f := by simpa [Simulator.run] using S.run_onLeft_bind (f := f) D .ret s
  have close := (h D.onLeft hD.onLeft).2
  have coins : (ideal.ex fun f => S.init.pr fun _ => D.run f = true) = ideal.pr (D.run · = true) :=
    ideal.ex_congr fun _ => S.init.ex_const _
  simpa only [Simulator.advantage, run_onLeft, ignores, coins, advantage, Law.pr_map] using close

/-- **Composition.** The attacker `A` queries the primitive, and the judge `V` checks its output with the construction. Then an attacker
with `qS` queries does almost as well when the construction is replaced by the ideal function. -/
theorem game [Nonempty Y] [Nonempty R] (h : Indifferentiable C primitive ideal (q + q') qS ε) {A : QueryAlg Q R α}
    (hA : A.AtMost q) {V : α → QueryAlg X Y Bool} (hV : ∀ a, (V a).AtMost q') :
    ∃ B : QueryAlg X Y α, B.AtMost qS ∧
      (primitive.pr fun p => (V (A.run p)).run (C p) = true) ≤ (ideal.pr fun f => (V (B.run f)).run f = true) + ε := by
  obtain ⟨S, h⟩ := h
  obtain ⟨few, close⟩ := h (A.onRight.bind fun a => (V a).onLeft.bind .ret)
    (hA.onRight.bind fun a => by simpa using (hV a).onLeft)
  simp only [Simulator.advantage, run_bind, run_onLeft, run_onRight, run_ret, S.run_onRight_bind, S.run_onLeft_bind,
    S.queries_onRight_bind, S.queries_onLeft_bind, Simulator.run, Simulator.queries, add_zero] at few close
  obtain ⟨s, hs, best⟩ := S.init.exists_mem_ex_le fun s => ideal.pr fun f => (V ((S.wrap A s).run f).1).run f = true
  have swap : (ideal.ex fun f => S.init.pr fun s => (V ((S.wrap A s).run f).1).run f = true) ≤ _ :=
    (Law.ex_comm _ _ _).trans_le best
  refine ⟨_, ((S.wrap A s).map Prod.fst).atMost_cutOff (A.run fun _ => Classical.arbitrary R) qS, ?_⟩
  rw [ideal.pr_congr_support (F := fun f => (V ((S.wrap A s).run f).1).run f = true) fun f hf => by
    rw [(cutOff_of_le _ (by simpa using few f hf s hs)).1, run_map]]
  linarith [(abs_le.1 close).2]

end Indifferentiable
end Cryptography
