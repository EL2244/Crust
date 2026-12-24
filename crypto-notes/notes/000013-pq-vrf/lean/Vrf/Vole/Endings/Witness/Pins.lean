import Vrf.Vole.Witness.Guesses
import Vrf.Vole.Proof.Ending
/-! # Pins: an ending changes the prover, the verifier and the simulator's choice of a counter, and nothing else -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {St W K : Type}

/-- All other parts are those of Ops.system. The prover draws its string and takes the first counter that gives a challenge
which the verifier takes and which has an opening. -/
theorem pin_wrapper (μ : Ending X) {Z : Type} {V : Z → Type} (O : Ops R Z V) (F) (U : Outer R St W K) (once t) :
    let Γ := μ.system O F U once t
    Γ = { O.system F U once t with prove := Γ.prove, verify := Γ.verify } ∧
    (∀ s w, Γ.prove s w = do let y ← sample (U.wit s w); μ.prove O (U.st s, y.2) y.1) ∧
    (¬ μ matches .one .. → Γ = O.system F U once t) ∧ (μ matches .one .. → μ.prove O = O.proveAll) := by
  refine ⟨rfl, fun _ _ => rfl, fun h => ?_, fun h => ?_⟩ <;> cases μ <;> first | rfl | cases h | exact (h rfl).elim
/-- The systems of both forms are these wrappers, with the form's t, and the prover runs once unless its coins are fresh. Their
simulators differ from those of Statement/System.lean in the counter alone, which is the first valid one. -/
theorem pin_systemAt :
    (∀ (F : LeanForm) μ (U : Outer (S := F.S) F.R St W K), let A := F.fakerAt μ
      F.systemAt μ U = μ.system (F.opsAt μ) A U (F.co ≠ .fresh) F.t ∧
      A = { leanFaker F.G F.z (μ.chain (S := F.S) F.R) id rfl F.sa F.co with found := A.found } ∧ ∀ p, A.found p =
        ((List.finRange _).find? fun i => decide (μ.Valid (fun _ => True) (p i))).map fun i => (i, μ.chal (p i))) ∧
    ∀ (F : Whole) μ (U : Outer (S := F.S) F.R St W K), let A := F.fakerAt μ
      F.systemAt μ U = μ.system (F.opsAt μ) A U (F.co ≠ .fresh) F.t ∧
      A = { wholeFaker F.G F.z F.tree F.cap (μ.chain (S := F.S) F.R) id rfl F.sa F.co with found := A.found } ∧ ∀ p, A.found p =
        ((List.finRange _).find? fun i => decide (μ.Valid (Fits F.G F.tree F.cap) (p i))).map fun i => (i, μ.chal (p i)) := by
  have o {Key Sent : Type} (co : Coins Key Sent) : co.once = (co ≠ .fresh) := by cases co <;> simp [Coins.once]
  exact ⟨fun F μ U => ⟨congrArg (μ.system _ _ U · _) (o _), rfl, μ.found_eq _ _ _⟩,
    fun F μ U => ⟨congrArg (μ.system _ _ U · _) (o _), rfl, fun p => by
      show μ.found _ (wholeFaker F.G F.z F.tree F.cap (μ.chain (S := F.S) F.R) id rfl F.sa F.co).found p = _
      unfold wholeFaker; exact μ.found_eq _ _ _ p⟩⟩
/-- The chain of an ending differs from the plain one after the rounds alone. -/
theorem pin_chain (μ : Ending X) : let C := μ.chain R
    C = { digests R X with chi := C.chi, third := C.third, last := C.last } ∧
    ((μ matches .two | .least ..) = false → C.chi = (digests R X).chi ∧ C.third = (digests R X).third) ∧
    (μ matches .plain | .two → C.last = lastCall) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩ <;> cases μ <;> first | exact ⟨rfl, rfl⟩ | rfl | cases h
/-- In both forms of message the secret is the cut witness, a guess is taken as it is, and `hiding` narrows the relation alone. -/
theorem pin_outer : ((Outer.leak R).secret = S.cut ∧ (Outer.leak R).proj = some) ∧
    (∀ a, (Outer.fixed R a).secret = S.cut ∧ (Outer.fixed R a).proj = some) ∧
    (∀ U : Outer R St W K, U.hiding = { U with rel := U.hiding.rel }) ∧
    (∀ x w, (Outer.leak R).hiding.rel x w ↔ R.Holds x w ∧ (Nonempty S.E → S.cut w ≠ 0)) ∧
    ∀ a s w, (Outer.fixed R a).hiding.rel s w ↔ R.Holds (s, a) w ∧ (Nonempty S.E → S.cut w ≠ 0) := by
  refine ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun x w => and_congr_right fun _ => ?_, fun a s w => and_congr_right fun _ => ?_⟩
  all_goals exact ⟨fun h => h _ ((PMF.mem_support_pure_iff ..).2 rfl), fun h y hy => by cases (PMF.mem_support_pure_iff ..).1 hy; exact h⟩
end Vrf.Vole
