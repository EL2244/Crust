import Vrf.Hash.Signed.Statement
import Vrf.Hash.Clock.Proof.Passes
import Vrf.Hash.Proof.Each
import Vrf.Hash.Lottery.Proof.Tables
/-! The hashes of the owners of clocked keys. An owner holds at most m keys. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Quantum Clock Lottery
variable {I X Msg Pk Aux α β : Type} {s : Shape}

/-- At most n hashes, and a result that meets P. -/
def Good (P : α → Prop) (n : ℕ) (p : Calls X α) : Prop := Law.Calls (fun _ => true) p n ∧ Leaves P p
abbrev C (X : Type) := Cost.calls (fun _ : X => Node) fun _ => true
namespace Good
variable {P : α → Prop} {P' : β → Prop} {p : Calls X α} {a b : ℕ}
theorem of (h : (C X).le p a) : Good (fun _ => True) a p := ⟨h, leaves_all (fun _ => trivial) p⟩
theorem mono (h : Good P a p) (l : a ≤ b) : Good P b p := ⟨Law.calls_mono h.1 l, h.2⟩
theorem pure {x : α} (h : P x) (a) : Good (X := X) P a (Pure.pure x) := ⟨trivial, h⟩
theorem bind {f : α → Calls X β} (h : Good P a p) (k : ∀ x, P x → Good P' b (f x)) : Good P' (a + b) (p >>= f) := by
  induction p generalizing a with
  | ret x => exact (k x h.2).mono (Nat.le_add_left ..)
  | draw l g ih => exact ⟨fun y hy => (ih y ⟨h.1 y hy, h.2 y⟩).1, Lottery.leaves_bind h.2 fun x hx => (k x hx).2⟩
  | ask x g ih => exact ⟨⟨h.1.1.trans (Nat.le_add_right ..), fun y => Law.calls_mono (ih y ⟨h.1.2 y, h.2 y⟩).1
      (by have := h.1.1; omega)⟩, Lottery.leaves_bind h.2 fun x hx => (k x hx).2⟩
theorem map {f : α → β} (h : Good P a p) (k : ∀ x, P x → P' (f x)) : Good P' a (f <$> p) :=
  h.bind (b := 0) fun x hx => ⟨trivial, k x hx⟩
theorem mapM {f : α → Calls X β} (h : ∀ x, (C X).le (f x) a) (l : List α) : Good (·.length = l.length) (a * l.length) (l.mapM f) := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons x l ih =>
    rw [List.mapM_cons]
    refine mono (bind (of (h x)) fun _ _ => bind (b := 0) ih fun _ e => ⟨trivial, congrArg (· + 1) e⟩) ?_
    rw [List.length_cons, Nat.mul_succ]; omega
theorem every {n : ℕ} {γ : Fin n → Type} {P : (i : Fin n) → γ i → Prop} {f : (i : Fin n) → Calls X (γ i)} (h : ∀ i, Good (P i) a (f i)) :
    Good (fun v => ∀ i, P i (v i)) (n * a) (Clock.every n f) := by
  induction n with
  | zero => exact pure (fun i => i.elim0) _
  | succ n ih =>
    refine mono (bind (h 0) fun _ u => bind (b := 0) (ih fun i => h i.succ) fun _ v => ⟨trivial, Fin.cases u v⟩) ?_
    rw [Nat.succ_mul]; omega
end Good

variable {H : Clock.Point s Msg → Calls X Node} (h : ∀ x, (C X).le (H x) 1)
def Few (u : State s) : Prop := u.keys.length ≤ s.m
include h
theorem cost_entry (x k o) : (C X).le (entry H x k o) 2 := (C X).bind (h _) fun _ => (C X).bind_pure (cost_short _ h _)
theorem good_enter (x k l) : Good Few (2 * s.m + 1) (enter H x k l) :=
  .mono (.bind (.of (h _)) fun _ _ => .bind (b := 0) (.mapM (cost_entry h x k) _) fun _ e => ⟨trivial, e.le.trans (by simp)⟩)
    (by simp; omega)
theorem good_tick {u : State s} (f : Few u) : Good Few (2 * s.m + 1) (tick H u) := by
  unfold tick; split_ifs
  · exact ⟨trivial, Nat.zero_le _⟩
  · exact good_enter h ..
  · exact .mono (.bind (b := 0) (.mapM (a := 1 * 1) (fun e => (C X).bind_pure (cost_ticks _ h ..)) _) fun _ e => ⟨trivial, e.le.trans f⟩)
      (by have : u.keys.length ≤ s.m := f; omega)
omit h in
theorem spend_le (u m l) : Leaves (·.2.length ≤ l.length) (spend H u m l) := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    refine Lottery.leaves_bind (leaves_all (fun _ => trivial) _) fun o _ => ?_
    have w : ∀ {p : Calls X (Option (Sig s) × List (Clock.Entry s))}, Leaves (·.2.length ≤ l.length) p → Leaves (·.2.length ≤ (e :: l).length) p :=
      fun {p} a => by simpa using Lottery.leaves_bind (f := pure) a fun x (hx : x.2.length ≤ _) => (hx.trans (Nat.le_succ _) : _)
    cases o with
    | none => exact w ih
    | some d => exact Lottery.leaves_bind (leaves_all (fun _ => trivial) _) fun _ _ =>
        Lottery.leaves_bind (leaves_all (fun _ => trivial) _) fun _ _ => Nat.le_succ _
theorem good_sign {u : State s} (f : Few u) (m) : Good (Few ·.2) (serves s) (sign H u m) := by
  refine .mono (.bind (b := 2 * s.m + 1) ⟨cost_spend _ h u m u.keys, spend_le u m _⟩ fun r e => .map (P := Few) ?_ fun _ a => a) ?_
  · split_ifs; exacts [good_tick h (e.trans f), ⟨trivial, e.trans f⟩]
  · have := Nat.mul_le_mul_left s.tries (show u.keys.length ≤ s.m from f); unfold serves; omega
theorem good_keygen (x) : Good (Few ·.2) (makes s) (keygen H x) := by
  have leaf (e) : (C X).le (leafOf H e) (s.c.v * s.c.L + s.w) := (C X).mono
    ((C X).bind (cost_values _ h ..) fun _ => (C X).bind (cost_ticks _ h ..) fun _ => cost_short _ h _) (by have := s.hw.1; omega)
  refine .mono (.bind (.of ((C X).each (a := 2 ^ (s.h - s.a) + s.w + s.c.v * s.c.L + 2) fun k => (C X).mono ((C X).bind ((C X).walk (fun _ _ => h _) ..)
    fun _ => (C X).bind (cost_entry h ..) leaf) ?_)) fun l _ => .bind (.of ((C X).each fun c => (C X).node (b := 0)
      (fun _ _ _ _ => cost_short _ h _) (fun _ => (C X).pure _) ..)) fun _ _ =>
        .bind (b := 0) (good_enter h ..) fun _ a => ⟨trivial, a⟩) ?_
  · have : k.val / s.m < 2 ^ (s.h - s.a) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel s.ha.2]; exact k.2
    omega
  · have : 2 ^ (s.h - s.g) * (1 * (2 ^ s.g - 1) + 0 * 2 ^ s.g) ≤ 2 ^ s.h := by
      conv_rhs => rw [← Nat.sub_add_cancel s.hg.1, pow_add]
      exact Nat.mul_le_mul_left _ (by simp)
    unfold makes; nlinarith
omit h

theorem priced : Priced := fun I X Msg Pk Aux s n c e other pk ho => by
  have h u x : (C X).le (oracle (e u) x) 1 := calls_call (R := fun _ : X => Node) (fun _ => true) (e u x)
  refine ⟨fun z => ∀ u, Few (z.2 u).st, fun i => ?_, fun x z f => ?_⟩
  · refine Good.map (Good.map (Good.every (P := fun _ y => Few y.2.st) fun u => Good.map (P := (Few ·.2)) ?_ fun _ a => a)
      fun _ a => a) fun _ a => a
    exact .mono (.bind (.of (a := 0) fun _ _ => trivial) fun x _ => .bind (good_keygen (h u) x) fun k a =>
      .bind (b := 0) (.of ((C X).map _ (ho i u))) fun _ _ => ⟨trivial, a⟩) (by omega)
  · have up {j} {γ : Type} {p : Calls X (γ × _)} (a : Good (fun r => Few r.2.st) (serves s) p) :
        Good (fun r => ∀ u, Few (r.2 u).st) (serves s) ((fun r => (r.1, Function.update z.2 j r.2)) <$> p) :=
      a.map fun r b u => by
        by_cases w : u = j
        · subst w; dsimp only; erw [Function.update_self]; exact b
        · dsimp only; erw [Function.update_of_ne w]; exact f u
    rcases x with ⟨j, m | _ | _⟩ <;> refine Good.map (up ?_) fun _ a => a
    · simp only [Evolving.answer]; split_ifs
      exacts [⟨trivial, f j⟩, .map (good_sign (h j) (f j) _) fun r a => by split_ifs <;> exact a]
    · simp only [Evolving.answer]; split_ifs
      exacts [⟨trivial, f j⟩, .mono (.map (good_tick (h j) (f j)) fun r a => a) (by unfold serves; exact Nat.succ_le_succ (Nat.le_add_left ..))]
    · exact ⟨trivial, f j⟩
end Vrf.Hash.Signed
