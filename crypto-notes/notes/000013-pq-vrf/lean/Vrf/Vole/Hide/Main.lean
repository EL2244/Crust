import Vrf.Vole.Endings.Hide
import Vrf.Vole.Proof.Fresh
import Vrf.Vole.Complete.Main
/-! # Theorem 3 -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype
open scoped ENNReal

theorem directCases : DirectCases := fun _ _ =>
  ⟨⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ h => h.1, fun _ _ h => h.2 (_, _) ((PMF.mem_support_pure_iff ..).2 rfl), fun _ _ _ => rfl⟩,
    fun _ => ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ h => h.1, fun _ _ h => h.2 (_, _) ((PMF.mem_support_pure_iff ..).2 rfl), fun _ _ _ => rfl⟩⟩
theorem leanHidesDirect : LeanHidesDirect := fun F St W K U x a M => leanEndHides F .plain St W K U x a M trivial
theorem wholeHidesDirect : WholeHidesDirect := fun F St W K U x a M => wholeEndHides F .plain St W K U x a M trivial
theorem leanHides : LeanHides := fun F M => leanHidesDirect F _ _ _ _ _ _ M (directCases _ _).1
theorem wholeHides : WholeHides := fun F M => wholeHidesDirect F _ _ _ _ _ _ M (directCases _ _).1
theorem wholeHidesShort : WholeHidesShort := fun F M r => wholeEndHidesShort F .plain _ _ _ _ _ _ M r trivial (directCases _ _).1
theorem leanHidesAt : LeanHidesAt :=
  fun F St W K U x a r b d hU hS hR hc ht hs hD hC hb hb' hd hd' ch h1 h2 h3 => by
  refine ⟨fun Q RQ E B q n hB => (leanHidesDirect F St W K U x a (2 ^ 256) hU hS hR (hc ▸ trivial) (by omega) (by positivity) (hc ▸ hs)
    (by exact_mod_cast hD.ge) (by exact_mod_cast hC) Q RQ E B q n hB).trans ?_, ht ▸ (leanLawful F _ _ _ U).guesses⟩
  have := leanFigure F.G F.z b d 0 hb hb' hd hd' (Nat.card_eq_fintype_card.trans ch) h1 h2 h3 hD
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul] at this
  have e : F.faker.stuck ≤ 1 / 2 ^ 1044 := (hashedStuck ..).trans_le this
  have z : shared F.co n F.t = 0 := by rw [hc]; rfl
  simp only [z, zero_add]
  gcongr
  exact (mul_le_mul_of_nonneg_left e n.cast_nonneg).trans_eq (mul_one_div ..)
theorem freshHeadAt : FreshHeadAt := fun F _ St W st rel x a M hH hc hS hR ht h0 ap hD hC =>
  freshHead F St W st rel x a _ hH hc (leanHidesDirect F _ _ _ _ _ _ M numbered_direct hS hR (hc ▸ trivial) ht h0 ap hD hC)
example {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) : O.Parts := O.parts
example : OneToOne := oneToOne
example : Explains := explains
example : LeanOpens := leanOpens
example : WholeOpens := wholeOpens
theorem zkOfFresh : FreshZk := freshZk
end Vrf.Vole
