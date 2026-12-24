import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Qrom.Proof.Played.Around
/-! # The tester around a quantum attacker is a fair player -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Core Quantum Qrom Claims
variable {P : Params} {α : Type}

instance : ∀ x, Nonempty (Reply P x)
  | .inl _ => ⟨fun _ => 0⟩ | .inr (.output _) => ⟨none⟩ | .inr (.act (.prove ..)) => ⟨none, [], none, []⟩
  | .inr (.act (.corrupt _)) => ⟨none⟩ | .inr (.peek _) => ⟨()⟩
/-- The tester passes each call on. -/
theorem tester_host (x s) : ∃ f : Reply P x → _, (Step6.tester P).host x s = .ask x fun r => .ret (r, f r) := by
  rcases x with x | e | (_ | _) | e <;> exact ⟨_, rfl⟩
theorem calls_left {o : Bytes ⊕ Ask → Bool} {o' : Bytes → Bool} (e : ∀ x, o (.inl x) = o' x) {p : Hashing P α} {n : ℕ}
    (h : p.Calls o' n) : (left p : Prog _ (Reply P) α).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨e x ▸ h.1, fun r => ih r (e x ▸ h.2 r)⟩
theorem own_tester (p : Prog _ (Reply P) α) (s) : Law.Own Sum.isLeft Sum.isLeft (Step6.tester P).host p s 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b s
  | ask x k ih =>
    obtain ⟨f, e⟩ := tester_host x s
    rcases x with x | x
    · exact fun r => ih r s
    · refine (if_neg Bool.false_ne_true).mpr ?_
      rw [e]; exact ⟨le_rfl, fun r => ih r _⟩
theorem sends_tester {p : Prog _ (Reply P) (Fin 1 × Input × Bytes)} {N : ℕ} (h : Law.Calls (!Sum.isLeft ·) p N) (s) :
    Law.Calls (!Sum.isLeft ·) (p.serve (Step6.tester P).host s >>= fun r => (Step6.tester P).last r.1 r.2) N := by
  induction p generalizing s N with
  | ret a => exact (calls_left (fun _ => rfl) (.none _ N)).map.law
  | draw d k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih =>
    obtain ⟨f, e⟩ := tester_host x s
    rw [Prog.serve, e]
    exact ⟨h.1, fun r => ih r (h.2 r) _⟩
theorem fair {A : Attacker (Fin 1 → Bytes) _ (Reply P) (Fin 1 × Input × Bytes)} {q d h N : ℕ} (c : A.Caps Sum.isLeft 1 q d h)
    (s : Sends Sum.isLeft A.shadow N) : Secrecy.Fair P ((Step6.tester P).run A.shadow) q d (h + 10) N := by
  refine ⟨?_, fun pk => sends_tester (s pk) _⟩
  have := around _ _ _ _ _ _ _ _ A.shadow (Step6.tester P) Sum.isLeft Sum.isLeft Sum.isLeft Sum.isLeft 1 q d h 1 0 0 10
    ((plays _ _ _ _ _ _ _ _ _ _).1 A _ c (fun _ => id) fun _ => id)
    (fun | .inl x, _, _ => ⟨call (R := Reply P) (.inl x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩) (fun _ => own_tester _ _)
    fun g s => (calls_left (o' := fun _ => true) (fun _ => rfl) ((verify_total ..).calls _)).map.law
  simpa [add_comm] using this
end Vrf.Lattice.Altered
