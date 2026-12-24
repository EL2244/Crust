import Vrf.Symmetric.Statement.SecrecyCounts
import Vrf.Nizk.Proof.Counts
/-! # Results on the paths that can occur, and counts under hosts -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {T : α → Prop} {T' : β → Prop} {p : Prog Q R α}

theorem Ends.imp {U : α → Prop} (h : Ends T p) (i : ∀ a, T a → U a) : Ends U p := by
  induction p with
  | ret a => exact i a h
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem Ends.of_leaves (h : Leaves T p) : Ends T p := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem Ends.all (p : Prog Q R α) (h : ∀ a, T a) : Ends T p := (Ends.of_leaves (Hop.leaves_true p)).imp fun a _ => h a
theorem Ends.bind {f : α → Prog Q R β} (h : Ends T p) (h' : ∀ a, T a → Ends T' (f a)) : Ends T' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem Ends.then {f : α → Prog Q R β} (p : Prog Q R α) (h' : ∀ a, Ends T' (f a)) : Ends T' (p >>= f) :=
  (Ends.all (T := fun _ => True) p fun _ => trivial).bind fun a _ => h' a
theorem Ends.map {f : α → β} (h : Ends (fun a => T' (f a)) p) : Ends T' (f <$> p) := h.bind fun _ h => h
theorem Ends.served (hp : Ends T p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Ends (fun r => T r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact Ends.then _ fun r => ih r.1 (hp _) r.2
theorem Ends.via (hp : Ends T p) (h : (x : Q) → Prog Q' R' (R x)) : Ends T (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw d k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact Ends.then _ fun r => ih r (hp _)
theorem Ends.calls {o : Q → Bool} {f : α → Prog Q R β} {a b : ℕ} (l : Ends T p) (h : Law.Calls o p a)
    (hf : ∀ x, T x → Law.Calls o (f x) b) : Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact Law.calls_mono (hf x l) (by omega)
  | draw d k ih => exact fun x hx => ih x (l x hx) (h x hx)
  | ask x k ih => exact ⟨h.1.trans (by omega), fun r => Law.calls_mono (ih r (l r) (h.2 r)) (by have := h.1; omega)⟩
/-- The state grows by k₁ at a call of one kind and by k₂ at a call of another. -/
theorem ends_size {o₁ o₂ : Q → Bool} {k₁ k₂ : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (size : σ → ℕ)
    (hh : ∀ x s, Ends (fun r => size r.2 ≤ size s + (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) (h x s)) {m₁ m₂ : ℕ}
    (h₁ : Law.Calls o₁ p m₁) (h₂ : Law.Calls o₂ p m₂) (s : σ) :
    Ends (fun r => size r.2 ≤ size s + (k₁ * m₁ + k₂ * m₂)) (p.serve h s) := by
  induction p generalizing m₁ m₂ s with
  | ret a => exact Nat.le_add_right ..
  | draw d k ih => exact fun b hb => ih b (h₁ b hb) (h₂ b hb) s
  | ask x k ih =>
    refine (hh x s).bind fun r hr => (ih r.1 (h₁.2 _) (h₂.2 _) r.2).imp fun y hy => hy.trans ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    simp only [Nat.add_sub_cancel_left, mul_add]; omega
theorem calls_two {o₁ o₂ : Q → Bool} {c : Q' → Bool} {k₁ k₂ : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c (h x s) (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) {m₁ m₂ : ℕ}
    (h₁ : Law.Calls o₁ p m₁) (h₂ : Law.Calls o₂ p m₂) (s : σ) : Law.Calls c (p.serve h s) (k₁ * m₁ + k₂ * m₂) := by
  simpa using Nizk.calls_serve (Finset.univ : Finset (Fin 2)) ![o₁, o₂] ![k₁, k₂] (h := h) (o' := c) (m := ![m₁, m₂])
    (fun x s => by simpa using hh x s) (p := p) (by simp [h₁, h₂]) s
theorem calls_aside {o : Q → Bool} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (h : Law.Calls (Sum.elim o fun _ => false) p n) : Law.Calls o (aside ν p) n :=
  Law.calls_map.2 (Nizk.calls_serve_le (fun
    | .inl x, _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)
    | .inr z, t => by rw [keeps]; cases t z; exacts [fun _ _ => trivial, trivial]) h _)
theorem Ends.aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Ends T p) : Ends T (aside ν p) := (h.served _ _).map
theorem calls_left {o : Q ⊕ Q' → Bool} {n : ℕ} (h : Law.Calls (o ∘ .inl) p n) : Law.Calls o (left (R' := R') p) n :=
  Nizk.calls_via_one (fun _ => Hop.calls_call _ le_rfl) h
theorem calls_right {o : Q' ⊕ Q → Bool} {n : ℕ} (h : Law.Calls (o ∘ .inr) p n) : Law.Calls o (right (R := R') p) n :=
  Nizk.calls_via_one (fun _ => Hop.calls_call _ le_rfl) h
theorem calls_none {o : Q → Bool} (p : Prog Q R α) (h : ∀ x, o x = false) : Law.Calls o p 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [h], fun r => by simpa using ih r⟩
theorem calls_foldr {ι : Type} {o : Q → Bool} {f : ι → Prog Q R α} {k : ℕ} (h : ∀ i, Law.Calls o (f i) k) (l : List ι) :
    Law.Calls o (l.foldr (fun i w => f i >>= fun _ => w) (pure ())) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact Hop.calls_le (h a) (fun _ => ih) (by simp [add_mul, add_comm])
theorem calls_mapM {ι : Type} {o : Q → Bool} {f : ι → Prog Q R α} {k : ℕ} (h : ∀ i, Law.Calls o (f i) k) (l : List ι) :
    Law.Calls o (l.mapM f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Hop.calls_le (h a) (fun _ => Hop.calls_add (m := 0) ih fun _ => trivial) (by simp [add_mul, add_comm])
theorem Ends.same {f : α → α} (h : Ends (fun a => f a = a) p) : (f <$> p).Same p := by
  induction p with
  | ret a => exact .of_eq (congrArg Prog.ret h)
  | draw d k ih => exact Prog.Same.sample_right d fun b hb => ih b (h b hb)
  | ask x k ih => exact Prog.Same.call_right x fun r => ih r (h r)
end Vrf.Symmetric
