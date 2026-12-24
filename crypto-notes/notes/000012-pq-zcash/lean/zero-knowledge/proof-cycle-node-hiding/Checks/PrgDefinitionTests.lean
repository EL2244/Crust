import NodeHiding.SeededDrawTests
import NodeHiding.LedgerPrivacy
/-! Tests of the definitions. -/
open Classical
noncomputable section
namespace DefinitionChecks
open Reproofs Law MaskedHiding Adv NodeHiding NodeHiding.HidingResults
variable {Ω P V Rq Rc Nm X Sd Os D₁ D₂ : Type} {cap : ℕ}
/-- ideal lines for any cap and all three types of hidden string -/
def rows (s₀ : Tab Sd Os Unit D₁ D₂ cap) : Rows X (Option (X → Tab Sd Os Unit D₁ D₂ cap)) (X → Tab Sd Os Unit D₁ D₂ cap) X
    (Tab Sd Os Unit D₁ D₂ cap) Sd Os Unit D₂ D₁ D₂ cap :=
  ⟨some, id, fun h c => h.or c, fun o w x => (o.or w).elim s₀ (· x), Prod.fst, fun _ _ => (), Prod.snd, id⟩
variable [Finite Nm] [Finite X] [Finite Os] [Finite Sd] [Nonempty Sd] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
set_option synthInstance.maxSize 1024 in
theorem prf_zero (s₀ : Tab Sd Os Unit D₁ D₂ cap) (g : Side Ω P V Rq Rc Nm _ Os X cap) (h : ∀ q, g.raw q = (none, none))
    (att : X → D₁ → D₂ → Rc) : g.prfs (rows s₀) att = 0 := by
  have z : ∀ p : Law Bool, adv p p = 0 := fun p => by simp [adv]
  have gv : ∀ q, g.given (rows s₀) q = (none, none) := fun q => by simp [Side.given, h, rows]
  have ky : ∀ t k x, (rows (X := X) s₀).keyed t k ((none, none), x) = k x := fun t k x => by simp [Rows.keyed, rows]
  unfold Side.prfs prf prfI
  refine (congrArg₂ _ (congrArg₂ _ ((congrArg _ (ext_E fun f => ?_)).trans (z _)) (z _)) (z _)).trans (by norm_num)
  simp only [E_bind]
  rw [← E_unif_equiv (Equiv.curry _ _ _), ← E_unif_equiv (Equiv.curry Nm X _),
    ← E_inj (I := Nm × X) (ι := fun p => (p.1, ((none : Option (X → Tab Sd Os Unit D₁ D₂ cap)),
      (none : Option (X → Tab Sd Os Unit D₁ D₂ cap))), p.2)) fun a b e => by simpa [Prod.ext_iff] using e]
  simp only [Side.on, gv, ky]; rfl

/-- prg can be 0 only without stretch; with the main sizes an unbounded test has advantage at least 1 - δ:
the pseudorandomness statements say something only for adversaries whose named distinguisher fails -/
theorem prg_unbounded {Td Tau : Type} [Finite Td] [Nonempty Td] [Finite Tau] [Nonempty Tau] (Fn : Td → Tau)
    (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) :
    1 - δ ≤ prg Fn (fun τ => ret (decide (∃ td, Fn td = τ))) ∧ prg Fn (fun _ => ret true) = 0 := by
  refine ⟨?_, by simp [prg, adv, bind_const]⟩
  have a := sim_branch_range Fn h1 h2
  have b : ((unif Tau).bind fun τ => ret (decide (∃ td, Fn td = τ))).w true = (unif Tau).Pr fun τ => ∃ td, Fn td = τ :=
    w_dec _ _
  have c : ((unif Td).bind fun td => ret (decide (∃ t, Fn t = Fn td))).w true = 1 := by
    simp [bind_const, w_eq]
  unfold prg adv
  rw [b, c, abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)
end DefinitionChecks
#print axioms DefinitionChecks.prf_zero
#print axioms DefinitionChecks.prg_unbounded
