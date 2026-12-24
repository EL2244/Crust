import Vrf.Symmetric.Written.Proof.Delta
/-! # The player and the tester keep the counts -/
noncomputable section
namespace Vrf.Symmetric.Writing
open Classical Vrf.Core Vole Qrom Function Effort
open Common hiding beside right
variable {Q Q' Z α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {S : Scheme Q R} {C : Writing S R'}
  {back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)} {E : Env Q R} {E' : Env Q' R'} {ρ : (z : Z) → PMF (V z)} (U : S.Users)
theorem own_free {G σ : Type} {RG : G → Type} {o : Q → Bool} {o' : G → Bool} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    (hh : ∀ x s, ¬ o x → Law.Calls o' (h x s) 0) (p : Prog Q R α) (s) : Law.Own o o' h p s 0 := by
  induction p generalizing s with
  | ret => trivial
  | draw _ _ ih => exact fun b _ => ih b s
  | ask x k ih =>
    by_cases c : o x
    · exact (if_pos c).mpr fun r => ih r s
    · exact (if_neg c).mpr (Law.spends_of_calls (hh x s c) le_rfl fun r m _ => Law.Own.mono (ih r.1 r.2) (Nat.zero_le m))
theorem reads_back {M : Type} {RM : M → Type} {p : Prog (Q ⊕ Z) (Two R V) α} {j} (h : Law.Plain (fun _ => true) p j) :
    Reads (Sum.elim Sum.isLeft all) (Sum.elim Sum.isLeft fun _ => false) (p.via (R' := Two (Two R RM) V) fun
      | .inl c => left (call (R := Two R RM) (.inl c)) | .inr z => right (call z)) j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih =>
    cases x
    exacts [⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨rfl, Nat.zero_le _, fun r => (ih r (h.2.2 r)).mono (Nat.sub_le ..)⟩]
variable (H : C.Faithful back E E' ρ)
include H
theorem Faithful.plays {m : Q' ⊕ _ → Bool} {m' : Q ⊕ _ → Bool} (a : ∀ y x, m' (.inl x) → m (.inl y)) (b : ∀ c, m' (.inr c) → m (.inr c))
    (A : (C.scheme.system U).Player α) {n} (hA : ∀ k, Law.Calls m (A k) n) (k) : Law.Calls m' ((C.player back U ρ α).run A k) n := by
  refine Law.calls_map.2 (Normal.calls_keeps _ (p := (A (C.put ∘ k)).serve (C.player back U ρ α).host () >>= fun r => pure r.1)
    (lawCalls_bind (b := 0) ?_ fun _ => by trivial) _)
  refine lawCalls_mono (Normal.calls_serve (k := 1) (hA _) (fun x s => ?_) _) (one_mul n).le
  rcases x with y | c
  · refine lawCalls_map _ ?_
    have one : Law.Calls all (back y) 1 := (Reads.of_plain (a := all) (H.one y) fun _ _ => rfl).calls
    cases e : m (.inl y)
    · exact Nizk.calls_via_zero (fun | .inl x => Hop.calls_call _ (by cases i : m' (.inl x); exacts [by simp [i], by simp [a y x i] at e])
                                     | .inr _ => Hop.calls_call _ le_rfl) _
    · exact Hop.calls_via (k := 1) one fun | .inl _ | .inr _ => Hop.calls_one _
  · exact lawCalls_map _ (Hop.calls_call _ (by have := b c; cases e : m' (.inr c) <;> simp_all))
omit H
theorem _root_.Vrf.Symmetric.writtenCounts : WrittenCounts := fun Q Q' Z R R' V S C back E E' ρ U H => by
  refine ⟨fun α A n => ⟨H.plays U (fun _ _ _ => rfl) (fun _ => id) A, H.plays U (fun _ _ => id) (fun _ => id) A⟩, fun fin ne lk j q d h => ?_⟩
  have ne₁ : ∀ x, Nonempty (Two R' (C.scheme.system U).Reply x) := by
    rintro (y | e | (_ | _) | p); exacts [ne y, ⟨none⟩, ⟨none, lk.some⟩, ⟨none⟩, p.elim]
  have ne₂ : ∀ x, Nonempty ((C.scheme.system U).Tests x) := by
    rintro (y | c | e); exacts [ne y, ne₁ (.inr c), ⟨none⟩]
  refine ⟨fun α _ A p => ?_, fun A p => ?_⟩
  · simpa using layered _ _ _ _ _ _ _ _ A (C.player back U ρ α) _ _ Sum.isLeft Sum.isLeft j q d h 1 0 0 0 p (.inr fun | .inl z, _ => fin z)
      (fun | .inl y, s, _ => ⟨_, reads_back (H.one y), rfl⟩) (fun i => own_free (fun | .inl _, _, n => (n rfl).elim | .inr _, _, _ => ⟨le_rfl, fun _ => trivial⟩) _ _)
      fun _ _ => trivial
  · simpa using layered _ _ _ _ _ _ _ _ A (C.tester back U ρ) _ _ Sum.isLeft Sum.isLeft j q d h 1 0 0 0 p (.inr fun | .inl z, _ => fin z)
      (fun | .inl y, s, _ => ⟨_, reads_back (H.one y), rfl⟩) (fun i => own_free
        (fun | .inl _, _, n => (n rfl).elim | .inr (.inl _), _, _ | .inr (.inr _), _, _ => ⟨le_rfl, fun _ => trivial⟩) _ _) fun _ _ => trivial
end Vrf.Symmetric.Writing
