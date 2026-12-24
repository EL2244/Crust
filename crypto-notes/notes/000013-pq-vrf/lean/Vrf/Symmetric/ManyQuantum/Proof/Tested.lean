import Vrf.Symmetric.ManyQuantum.Proof.Lift
import Vrf.Symmetric.ManyQuantum.Statement.Tested
import Vrf.Symmetric.Crate.Proof.Joined
/-! # From δ to pseudorandomness, with named hashes -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Common Vole Qrom
open Vrf.Core hiding Played
theorem namedTested : NamedTested := fun _ _ _ _ _ _ _ _ D _ _ _ _ N m Y μ M E A => by
  let S := N.outputsAny m Y
  have : ∀ c, Nonempty (S.Tests c) := by
    rintro (((c | c) | c) | (e | (_ | _) | p) | e)
    exacts [inferInstance, inferInstance, ⟨μ.support_nonempty.some⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩, ⟨none⟩]
  have msg {m : _ → Bool} {u} (hm : ∀ x, (m (.inr x)).toNat ≤ u) (b x s) : Law.Calls m ((S.answers (fun _ => μ) b).host (.inr x) s) u := by
    rcases x with x | x
    · exact ⟨hm _, fun _ => trivial⟩
    · refine ⟨hm _, fun y => Law.calls_mono (n := 0) ?_ (Nat.zero_le _)⟩
      refine Hop.calls_ite (c := m) trivial (Law.calls_map.2 ?_)
      cases s.2.2 x
      exacts [fun _ _ => trivial, trivial]
  refine ⟨(deltaHides _ _ _ _).1 M E A, fun b n hn => ⟨fun k => (Proof.calls_run (c := S.answers (fun _ => μ) b)
    (n₁ := 0) (n₃ := 0) (fun _ => trivial) (fun x s => ?_) (fun _ _ => trivial) hn k |> (Law.calls_mono · (by omega))), fun o _ _ _ _ hA => ?_⟩⟩
  · cases x
    exacts [⟨le_rfl, fun _ => trivial⟩, msg (fun _ => le_rfl) ..]
  have v : Lifting (S.answers (fun _ => μ) b) Sum.isLeft (Sum.elim o fun _ => false) Sum.isLeft (Sum.elim o fun _ => false) id 0 0 := by
    refine ⟨?_, fun _ => ⟨trivial, rfl⟩, ?_, fun _ _ => trivial⟩
    · rintro (x | x) s hx
      exacts [⟨_, by exact ⟨rfl, by cases e : o x <;> simp [e], fun _ => trivial⟩, rfl⟩, nomatch hx]
    · rintro (x | x) s hx
      exacts [(hx rfl).elim, msg (fun _ => le_rfl) ..]
  simpa using v.played hA hn
end Vrf.Symmetric.Many
namespace Vrf.Symmetric.AsconVrf.Many
open Classical Common Vole Qrom Quantum
open Vrf.Core hiding Played
theorem derivedTested : DerivedTested := fun In G c z r m => by
  intro N S M E μ A q d h n hA hn B
  refine ⟨fun b => ⟨⟨hA.1, fun k => caps_onward _ b (hA.2 k) _⟩, fun k => calls_onward _ b (hn k) _⟩, ?_⟩
  let A' : Attacker S.Pub _ S.Tests Prop := ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩
  have e (b) : computing (B b) = (A'.inside (S.answers μ b)).shadow :=
    funext fun k => congrArg (Tree.shadow · A.start) (solve_serve ..)
  have one (b) := delta_same μ M E ((((deltaHides _ _ S μ).2 b).2.2 A').2 q d h ⟨hA.1, fun k => caps_solve _ (hA.2 k)⟩).2
  rw [e, e, ← one, ← one]
  exact (deltaHides _ _ S μ).1 M E A'.shadow
end Vrf.Symmetric.AsconVrf.Many
