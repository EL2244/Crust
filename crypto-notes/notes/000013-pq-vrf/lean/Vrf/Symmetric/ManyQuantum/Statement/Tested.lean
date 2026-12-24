import Vrf.Symmetric.ManyQuantum.Statement.Derived
/-! # From δ to pseudorandomness, with named hashes -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Common Vole Qrom
open Vrf.Core hiding Played
/-- **Pseudorandomness with named hashes** is at most δ at two players, which keep the tester's counts. -/
def NamedTested : Prop := EachTold fun D _ _ => ∀ (N : D.Named) m (Y : Type) (μ : PMF Y) (M : (N.outputsAny m Y).Sim) E (A : (N.outputsAny m Y).Tester),
  let B (b : Bool) := ((N.outputsAny m Y).answers (fun _ => μ) b).run A
  |(N.outputsAny m Y).pseudorandom E (fun _ => μ) A| ≤ M.delta E (fun _ => μ) (B true) + M.delta E (fun _ => μ) (B false) ∧
  ∀ b n, Sends Sum.isLeft A n → Sends Sum.isLeft (B b) n ∧ ∀ (o : _ → Bool) j q d h,
    Played Sum.isLeft (Sum.elim o fun _ => false) j q d h A → Played Sum.isLeft (Sum.elim o fun _ => false) j q d h (B b)
end Vrf.Symmetric.Many
namespace Vrf.Symmetric.AsconVrf.Many
open Classical Common Vole Qrom Quantum
open Vrf.Core hiding Played
/-- **With derived coins,** a tester that calls the permutation gives two attackers with its counts, as in Derived, and its advantage
at Ascon's permutation is at most δ at both. -/
def DerivedTested : Prop := ∀ (In : Type) G c z r m, let N := named In G c z (.derived r); let S := N.outputsAny m Cipher.Dg
  ∀ (M : S.Sim) E μ (A : Attacker S.Pub (_ ⊕ Bool × Block) (Two S.Tests fun _ => Block) Prop) (q d h n : ℕ),
  A.Caps (Sum.elim Sum.isLeft all) 1 q d h → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) →
  let B (b : Bool) : N.Caller Cipher.Dg m fun _ : Bool × Block => Block := let C := S.answers μ b
    A.inside ⟨C.σ, fun k => left (C.first k), onward C.host, fun a s => left (C.last a s)⟩
  (∀ b, (B b).Caps (Sum.elim Sum.isLeft all) 1 q d h ∧ ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) ((B b).tree k).skel n) ∧
  |S.pseudorandom E μ fun k => (solve (both Ascon.P) (A.tree k)).shadow A.start| ≤ M.delta E μ (computing (B true)) + M.delta E μ (computing (B false))
end Vrf.Symmetric.AsconVrf.Many
