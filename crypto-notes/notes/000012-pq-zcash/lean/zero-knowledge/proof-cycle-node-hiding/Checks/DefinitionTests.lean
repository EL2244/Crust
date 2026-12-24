import NodeHiding.NodeSeededDraws
import NodeHiding.NodeBoundInstances
import NodeHiding.ViewInstance
/-! Tests of the definitions. -/
open Finset Classical
noncomputable section
namespace DefinitionChecks
open Reproofs Law MaskedHiding Adv NodeHiding NodeHiding.HidingResults
variable {K F Id Rt Pf Dt Z : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F)

/-- The conditions on a registry put no condition on verifier, apps, table, hashes, wire: the empty circuit meets them. -/
theorem zsc_any {e : ℕ} (R : Reg K F Id Rt Pf Dt Z e) (h out) :
    ∃ N : NodeFormat K F Id Rt Pf Dt Z Empty e, N.R = R ∧ N.h = h ∧ N.out = out ∧ N.ZSC S := by
  refine ⟨⟨fun _ => ⟨0, 0, 0, 0⟩, R, ⟨fun _ s => s.elim, fun _ _ _ s => s.elim,
    fun st inp d => tb (R.pub st inp d) 0 0⟩, h, out⟩, rfl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ s => s.elim, fun st inp d _ _ => ?_⟩
  exact ⟨tb_shape 0 0, by simp [app], by simp [ww, ip, tot], by simp [ww, ip, tot], by simp [ww, ip, tot], tb_pub 0 0⟩

include S in
/-- Setup fixes both sizes: K has 2^64 elements and F has 2^192. -/
theorem setup_sizes [Finite K] [Finite F] : Nat.card K = 2 ^ 64 ∧ Nat.card F = 2 ^ 192 := by
  have k : Nat.card K = 2 ^ 64 := words_card S
  have c := Nat.card_congr S.col.toEquiv
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin] at c
  refine ⟨k, ?_⟩
  have p : 0 < Nat.card K := Nat.card_pos
  rw [show 55 = 52 + 3 by rfl, pow_add] at c
  rw [Nat.eq_of_mul_eq_mul_left (by positivity) c, k, ← pow_mul]

/-- The comparison of records: released bytes can agree always, since in the toy family the object of the id
without slot reads neither input nor draws. -/
theorem bytes_can_agree [CharP F 2] [Finite K] [Finite F] {e : ℕ} (b) (R₀ : Reg K F Bool K F (K × K) Z e) (hn h) (r i i' d₁ d₂ d₁' d₂') :
    let T := ((Toy.node b R₀ hn h).node S).two
    T.res (false, r) (T.att (false, r) i d₁ d₂) = T.res (false, r) (T.att (false, r) i' d₁' d₂') := by
  intro T
  simp [T, Node.two, NodeFormat.node, Toy.node, Reg.acc, Toy.reg]
end DefinitionChecks
#print axioms DefinitionChecks.zsc_any
#print axioms DefinitionChecks.setup_sizes
#print axioms DefinitionChecks.bytes_can_agree
