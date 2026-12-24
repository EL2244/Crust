import Vrf.Ring.Statement.Counts
import Common.Tools.Calls
/-! # Counting calls through loops and through the simulated world -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {P : α → Prop} {P' : β → Prop}

theorem leaves_all (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem leaves_map {p : Prog Q R α} {f : α → β} (hp : Leaves P p) (hf : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) :=
  leaves_bind hp hf
theorem leaves_mono {P₂ : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P₂ a) : Leaves P₂ p := by
  have := leaves_map (f := id) hp h
  rwa [id_map] at this
theorem leaves_serve {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b) s
  | ask x _ ih => exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem leaves_via {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask x _ ih => exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) (h x)) fun r _ => ih r (hp r)
theorem leaves_forEach (l : List α) (f : α → Prog Q R β) : Leaves (·.length = l.length) (forEach l f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) (f a)) fun _ _ =>
      leaves_bind ih fun _ h => congrArg (· + 1) h
theorem calls_bind_upto {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a) (hl : Leaves P p)
    (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hl).mono (Nat.le_add_left ..)
  | draw _ _ ih => exact fun c => ih c (hp c) (hl c)
  | ask x _ ih => exact ⟨hp.1.trans (Nat.le_add_right ..), fun c => (ih c (hp.2 c) (hl c)).mono (by have := hp.1; omega)⟩
theorem calls_forEach {l : List α} {f : α → Prog Q R β} {b n : ℕ} (hf : ∀ a ∈ l, (f a).Calls o b) (hn : l.length ≤ n) :
    (forEach l f).Calls o (n * b) := by
  refine Prog.Calls.mono (a := l.length * b) ?_ (Nat.mul_le_mul_right _ hn)
  clear hn
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact (hf a List.mem_cons_self).bind_le (fun _ => (ih fun a h => hf a (List.mem_cons_of_mem _ h)).map)
      (by simp [Nat.add_mul, Nat.add_comm])
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {m : ℕ} (hh : ∀ x s, (h x s).Calls o' (o x).toNat)
    {p : Prog Q R α} (hp : p.Calls o m) (s : σ) : (p.serve h s).Calls o' m := by
  simpa using Prog.Calls.serve (k := 1) (by simpa using hh) hp s
theorem calls_via {h : (x : Q) → Prog Q' R' (R x)} {m : ℕ} (hh : ∀ x, (h x).Calls o' (o x).toNat)
    {p : Prog Q R α} (hp : p.Calls o m) : (p.via h).Calls o' m := by
  simpa using Prog.Calls.via (k := 1) (by simpa using hh) hp
theorem calls_lookup {A B : Type} [Fintype B] [Nonempty B] (a : A) (T : A → Option B) (m : ℕ) :
    (lookup (R := R) a T).Calls o m := by
  unfold lookup; split
  exacts [trivial, fun _ => trivial]
theorem calls_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {m : ℕ}
    (hp : p.Calls (Sum.elim o fun _ => false) m) : (aside ν p).Calls o m := by
  refine (calls_serve (fun c T => ?_) hp _).map
  cases c with
  | inl x => exact (Prog.Calls.call x).map
  | inr z => simp only [keeps]; split; exacts [trivial, fun _ => trivial]
theorem calls_own {Z : Type} {V : Z → Type} (p : Prog Z V α) (m : ℕ) :
    (own (RG := R) p).Calls (Sum.elim o fun _ => false) m :=
  calls_via (o := fun _ => false) (fun _ => Prog.Calls.call _) (Prog.Calls.none p m)
end

variable {W : Ideal.World} {K X M V E α : Type} {RE : E → Type} (S : Scheme W K X M V)
theorem calls_closeWorld {o : W.Z → Bool} {p : Prog (W.Z ⊕ E) (Two W.R fun _ => Unit) α} {m : ℕ}
    (hp : p.Calls (Sum.elim o fun _ => false) m) : (closeWorld (fun _ => pure ()) p).Calls o m :=
  calls_via (fun c => by cases c; exacts [Prog.Calls.call _, trivial]) hp
namespace Scheme
theorem calls_inside {o : W.Z ⊕ E → Bool} (w : Bool) {p : S.Sim E RE α} {m : ℕ}
    (hp : p.Calls (fun | .other g => o g | _ => false) m) : (S.inside w p).Calls o m := by
  refine calls_aside _ (calls_serve (fun c t => ?_) hp _).map
  cases c with
  | other g => exact (Prog.Calls.call _).map
  | hash z => exact calls_own _ _
  | simulate s => exact (calls_own _ _).map
  | check s π => exact (calls_own _ _).map
  | guesses => trivial
theorem leaves_inside {P : α → Prop} (w : Bool) {p : S.Sim E RE α} (hp : Leaves P p) : Leaves P (S.inside w p) :=
  leaves_map (leaves_serve (leaves_map (leaves_serve hp _ _) fun _ h => h) _ _) fun _ h => h
theorem calls_pub {o : W.Z → Bool} {m : Try (W.Z ⊕ E) S.Z (S.St × S.C) S.Pf → Bool} (e : ∀ z, m (.other (.inl z)) → o z)
    {p : Prog W.Z W.R α} {n : ℕ} (hp : p.Calls o n) : (S.pub (RE := RE) p).Calls m n :=
  calls_via (fun z => (Prog.Calls.call _).mono (by have := e z; revert this; cases m _ <;> cases o z <;> simp)) hp
end Scheme

end Vrf.Ring
