import Vrf.Symmetric.Statement.AsconBridge
import Vrf.Symmetric.Proof.Ends
import Vrf.Symmetric.Ideal.Proof.Tie
/-! # Further calls, passed on or answered by draws -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom
open Common hiding right
open Quantum (Code)
variable {Q G I J M α β : Type} {R : Q → Type} {RG : G → Type} {RM : M → Type} (d : (m : M) → PMF (RM m))

theorem drawn_left (p : Prog Q R α) : drawn d (left p) = p := by rw [drawn, left, via_via]; simp only [via_call, via_self]
theorem drawn_passing (c : Code I R α J RG β) (p j) : drawn d ((passing RM c).run p j) = c.run (fun i => drawn d (p i)) j := by
  have l {γ} := @drawn_left G M γ RG RM d
  simp only [drawn] at l
  simp only [Code.run, passing, drawn, via_bind, l, via_serve, serve_via]
  refine bind_congr fun y => congrArg (· >>= _) (congrArg (Prog.serve · _ _) (funext₂ fun x s => ?_))
  cases x
  · exact (l _).trans (serve_call ..).symm
  · simp only [via_map, Core.right, via_call, serve_sample]
theorem drawn_layer (L : Layer I R α J RG β) (p j) : drawn d ((passingLayer RM L).run p j) = L.run (fun i => drawn d (p i)) j := by
  have l {γ} (p : Prog _ (Two RG L.V) γ) : (p.via (Q' := (G ⊕ M) ⊕ L.Z) (R' := Two (Two RG RM) L.V) fun
      | .inl x => left (left (call x)) | .inr z => right (call z)).via
      (Proof.onLeft fun | .inl x => call x | .inr m => sample (d m)) = p := by
    rw [via_via]; refine .trans (congrArg (p.via ·) (funext fun x => ?_)) (via_self p)
    cases x <;> simp only [left, Core.right, via_call, Proof.onLeft]
  refine (AsconVrf.aside_via ..).trans (congrArg (aside L.ν) ((via_bind ..).trans ((congrArg (· >>= _) (l _)).trans (bind_congr fun y =>
    (via_bind ..).trans ((congrArg (_ >>= ·) (funext fun r => l _)).trans (congrArg (· >>= _) ?_))))))
  refine (via_serve ..).trans (.trans (congrArg (Prog.serve · _ _) (funext₂ fun x s => ?_)) (serve_via ..).symm)
  cases x
  · exact (l _).trans (serve_call ..).symm
  · rfl
theorem calls_drawn {o : Q → Bool} {p : Prog (Q ⊕ M) (Two R RM) α} {n} (h : Law.Calls (onOracle o) p n) : Law.Calls o (drawn d p) n :=
  Nizk.calls_via_one (fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => Hop.calls_sample _) h
variable {d} (hd : ∀ m r, r ∈ (d m).support)
include hd
theorem calls_of_drawn {o : Q → Bool} {p : Prog (Q ⊕ M) (Two R RM) α} {n} (h : Law.Calls o (drawn d p) n) : Law.Calls (onOracle o) p n := by
  induction p generalizing n with
  | ret => trivial
  | draw _ _ ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => cases x; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨Nat.zero_le _, fun r => ih r (h r (hd _ r))⟩]
theorem ends_of_drawn {T : α → Prop} {p : Prog (Q ⊕ M) (Two R RM) α} (h : Ends T (drawn d p)) : Ends T p := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => cases x; exacts [fun r => ih r (h r), fun r => ih r (h r (hd _ r))]
omit hd
theorem passing_calls (c : Code I R α J RG β) {p n} (h : ∀ i, Law.Calls Sum.isRight (p i) n) (j) :
    Law.Calls Sum.isRight ((passing RM c).run p j) n :=
  Hop.calls_le (n := 0) (calls_left (calls_none _ fun _ => rfl)) (fun _ => Hop.calls_add (m := 0) (Nizk.calls_serve_le (fun
    | .inl _, _ => calls_left (calls_none _ fun _ => rfl) | .inr _, _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)) (h _) _)
    fun _ => calls_left (calls_none _ fun _ => rfl)) (by omega)
theorem layer_calls (L : Layer I R α J RG β) {p n} (h : ∀ i, Law.Calls Sum.isRight (p i) n) (j) :
    Law.Calls Sum.isRight ((passingLayer RM L).run p j) n :=
  have z {γ} (p : Prog _ (Two RG L.V) γ) : Law.Calls (Sum.elim Sum.isRight fun _ => false) (p.via (Q' := (G ⊕ M) ⊕ L.Z) (R' := Two (Two RG RM) L.V) fun
      | .inl x => left (left (call x)) | .inr z => right (call z)) 0 :=
    Nizk.calls_via_zero (fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => Hop.calls_call _ le_rfl) p
  calls_aside _ (Hop.calls_le (n := 0) (z _) (fun _ => Hop.calls_add (m := 0) (Nizk.calls_serve_le (fun
    | .inl _, _ => z _ | .inr _, _ => Law.calls_map.2 (Hop.calls_call _ le_rfl)) (h _) _) fun _ => z _) (by omega))
theorem calls_via_two {Q' : Type} {R' : Q' → Type} {o₁ o₂ : Q → Bool} {o : Q' → Bool} {h : (x : Q) → Prog Q' R' (R x)}
    (hh : ∀ x, Law.Calls o (h x) (1 * (o₁ x).toNat + 1 * (o₂ x).toNat)) {p : Prog Q R α} {a b} (h₁ : Law.Calls o₁ p a) (h₂ : Law.Calls o₂ p b) :
    Law.Calls o (p.via h) (a + b) := by
  have := calls_two (h := fun x (s : Unit) => (·, s) <$> h x) (fun x s => Law.calls_map.2 (hh x)) h₁ h₂ ()
  rw [serve_still, one_mul, one_mul] at this; exact Law.calls_map.1 this

end Vrf.Symmetric
