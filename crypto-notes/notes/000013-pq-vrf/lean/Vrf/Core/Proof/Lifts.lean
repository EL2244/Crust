import Common.Tools.Same
import Common.Hops.Proof.Basic
import Quantum.Lift.Proof.Played
import Vrf.Core.Statement.Laws
/-! # Lifts and counts of a reduction, from its single steps -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common Quantum
variable {I J Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool} {a : G → Bool}

theorem plain_call {x : Q} (h : o x) {k : ℕ} (hk : 1 ≤ k) : Law.Plain o (call x : Prog Q R _) k := ⟨h, hk, fun _ => trivial⟩
/-- Steps with counted oracle calls, around an attacker with `N` messages. -/
theorem lifted_of_calls {c : Code I R α J RG β} {n₁ w n₃ N : ℕ} (pw : Law.Pointwise o a 1 c.host)
    (hf : ∀ j, Law.Calls a (c.first j) n₁) (hw : ∀ x s, ¬ o x → Law.Calls a (c.host x s) w) (hl : ∀ r s, Law.Calls a (c.last r s) n₃)
    {A : Attacker I Q R α} (hN : Sends o A.shadow N) : Lifted c o a (n₁ + w * N + n₃) A := fun q d h u => by
  have := (Lifting.serve _ _ _ _ _ _ _ _ A c o a q d h n₁ (w * N) n₃ (fun j => Law.spends_of_calls (hf j) le_rfl fun y _ _ =>
    Lifting.own_of_calls (m := (!o ·)) (fun x hx => by simpa using hx) hw (hN y.1) y.2) hl).1 1 u pw
  rwa [one_mul] at this
theorem own_zero {host : (x : Q) → σ → Prog G RG (R x × σ)} (hw : ∀ x s, ¬ o x → Law.Calls a (host x s) 0) (p : Prog Q R α) (s : σ) :
    Law.Own o a host p s 0 := by
  induction p generalizing s with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b s
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r s
    · exact (if_neg hx).mpr (Law.spends_of_calls (hw x s hx) le_rfl fun r n _ => (ih r.1 r.2).mono (Nat.zero_le _))
/-- Steps with no oracle call of their own. -/
theorem lifted_free {c : Code I R α J RG β} (pw : Law.Pointwise o a 1 c.host) (hf : ∀ j, Law.Calls a (c.first j) 0)
    (hw : ∀ x s, ¬ o x → Law.Calls a (c.host x s) 0) (hl : ∀ r s, Law.Calls a (c.last r s) 0) (A : Attacker I Q R α) :
    Lifted c o a 0 A := fun q d h u => by
  have := (Lifting.serve _ _ _ _ _ _ _ _ A c o a q d h 0 0 0 (fun j => Law.spends_of_calls (hf j) le_rfl fun y _ _ =>
    own_zero hw _ y.2) hl).1 1 u pw
  rwa [one_mul] at this
theorem calls_serve {m : Q → Bool} {host : (x : Q) → σ → Prog G RG (R x × σ)} (hh : ∀ x s, Law.Calls a (host x s) (m x).toNat)
    {p : Prog Q R α} {N : ℕ} (hp : Law.Calls m p N) (s : σ) : Law.Calls a (p.serve host s) N := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact Hop.calls_le (p := host x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (Nat.add_sub_cancel' hp.1).le
theorem calls_run {m : Q → Bool} {c : Code I R α J RG β} {n₁ n₃ N : ℕ} (hf : ∀ j, Law.Calls a (c.first j) n₁)
    (hh : ∀ x s, Law.Calls a (c.host x s) (m x).toNat) (hl : ∀ r s, Law.Calls a (c.last r s) n₃) {p : I → Prog Q R α}
    (hp : ∀ i, Law.Calls m (p i) N) (j : J) : Law.Calls a (c.run p j) (n₁ + (N + n₃)) :=
  Hop.calls_add (hf j) fun y => Hop.calls_add (calls_serve hh (hp y.1) y.2) fun r => hl r.1 r.2
theorem relays_of {c : Code I R α J RG β} {f : Q → G} {n : ℕ} {on : G → Bool}
    (h : ∀ m : G → Bool, (∀ y, m y → on y) → (∀ j, Law.Calls m (c.first j) 0) ∧ (∀ x s, Law.Calls m (c.host x s) (m (f x)).toNat) ∧
      ∀ r s, Law.Calls m (c.last r s) n) : Relays c f n on := fun m p N hm hp j => by
  simpa using calls_run (h m hm).1 (h m hm).2.1 (h m hm).2.2 hp j
/-- One call, and then a value. -/
theorem calls_map_call {m : Q → Bool} (x : Q) (f : R x → β) {n : ℕ} (h : (m x).toNat ≤ n) : Law.Calls m (f <$> call x) n :=
  ⟨h, fun _ => trivial⟩
theorem calls_anyOf {m : Q → Bool} {k : ℕ} (l : List α) {f : α → Prog Q R Prop} (h : ∀ x, Law.Calls m (f x) k) :
    Law.Calls m (anyOf l f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact Hop.calls_le (h x) (fun _ => Hop.calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul, add_comm])

/-! ## Code that passes calls on -/
theorem thenDo_run (f : α → Prog Q R β) (A : I → Prog Q R α) (i : I) : (thenDo f).run A i = A i >>= f := by
  show (A i).serve (fun x s => (·, s) <$> call x) () >>= _ = _
  rw [Lifting.serve_pass]; exact Law.map_bind _ _ _
theorem thenDo_pointwise (f : α → Prog Q R β) {o : Q → Bool} {a : Q → Bool} (h : ∀ x, o x → a x) :
    Law.Pointwise o a 1 (thenDo (I := I) f).host := fun x _ hx => ⟨call x, plain_call (h x hx) le_rfl, rfl⟩
theorem judged {game : Env Q R → (Unit → Prog Q R α) → ℝ} (f : α → Prog Q R Prop) (e : ∀ E A, game E A = E.Pr (A () >>= f)) :
    Judged game := ⟨f, Lifting.playedBy (fun _ => rfl) (thenDo_pointwise f fun _ _ => rfl), fun E A => by rw [e, thenDo_run]⟩
theorem played {c : Code I R α Unit RG Prop} {k : ℕ} (pw : Law.Pointwise o (fun _ => true) k c.host) : Played c o k := by
  intro A j q d h u B
  have m : (A.inside c).Meets (fun _ => false) (Law.Plain (fun _ => true) · (j * k)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
  refine ⟨m, fun E M => ?_⟩
  have s : Alike (c.run A.shadow ()) ((A.inside c).shadow ()) := by
    refine (congrArg (Alike _) (shadow_after (c.first ()) _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve c.last (u.2 y.1) (fun f v => stays_plain pw v) _ _
  have b := Lifting.born Unit G Prop RG E _ M (A.inside c) _ (j * k) q d 0 () (fun a => if a then 1 else 0) m
  rw [tsum_eq_single True fun a ha => by rw [if_neg fun t => ha (eq_true t), mul_zero], if_pos trivial, mul_one] at b
  rw [Lifting.law_same ⟨M⟩ (Lifting.same_alike s)]
  exact b
theorem same_run {A A' : I → Prog Q R α} (e : ∀ i, Same (A i) (A' i)) (c : Code I R α J RG β) (j : J) :
    Prog.Same (c.run A j) (c.run A' j) := Prog.Same.right _ fun y => Prog.Same.left (Prog.Same.serve (e y.1) _ _) _
end Vrf.Core.Proof
