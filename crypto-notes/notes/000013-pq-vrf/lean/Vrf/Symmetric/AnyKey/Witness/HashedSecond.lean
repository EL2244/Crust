import Vrf.Symmetric.AnyKey.Witness.ReadSecond
import Vrf.Symmetric.Ruled.Witness.Instances
/-! # Hashed trees under any key, with numbers -/
noncomputable section
namespace Vrf.Symmetric.AnyKey.Witness
open Classical Vrf.Core Vole AsconVrf Fintype
open Common hiding beside right
/-- A fork has chance at most 2^-61 after 2^64 classical calls or 2^32 quantum queries in sequence. -/
def Rare {Q : Type} {R : Q → Type} (S : Scheme Q R) (E : Env Q R) : Prop :=
  ∀ e A, Usual e → e.Fits Qrom.all (A ()) → S.forks E A ≤ 1 / 2 ^ 61
/-- At 9 trees and 112 bits, forks are rare for both salts and for the running transcript. With digests an honest proof is never wrong,
and is missing with chance at most 2^-1044. -/
def HashedAt : Prop := let G := Crt.even 9 112; let co := Coins.derived ()
  (let z := Real.sizes (2 ^ 48 / 9) 64; let E := withOuter Unit (hashWorld Unit G 136 z)
    ∀ name, name = Stmt.name ∨ name = id →
      Rare (hashedBy Unit G 136 z co name) E ∧ Correct (hashedBy Unit G 136 z co name) E (1 / 2 ^ 1044)) ∧
  let z : Sizes := ⟨Real.Long, Unit, Scripts, Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, false, false⟩
  Rare (scripted Unit G 136 z co (.refl _)) (withOuter Unit (hashWorld Unit G 136 z))
theorem rare {Q : Type} {R : Q → Type} {S : Scheme Q R} {E T μ dg v} (a : AnyKey S.toVerifier E T μ (hashedErr v dg)) (hv : v = 213632) :
    Rare S E := fun e A he f => by
  have w := work_usual he (n := (2 + 2) * (v + 2)) (by omega)
  refine (a.forks e A f).trans ((Ruled.figures.1 _ _ _ 2 (w.trans (by norm_num))).trans ?_)
  calc _ ≤ 1.04 * (5 * 2 ^ 64) / 2 ^ 128 := by gcongr
    _ ≤ (1 / 2 ^ 61 : ℝ) := by norm_num
theorem nv_F (z co) : nv (F z co).S (F z co).R = 213632 := by
  have e : card (F z co).S.E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have w : ∑ i, 2 ^ ((F z co).S.n i + 1) = 53248 := (by decide : ∑ i : Fin 9, 2 ^ (Crt.depth 9 112 i - 1 + 1) = 53248)
  rw [nv, w, e, show (F z co).R.more = 0 from rfl]
theorem hashedAt : HashedAt := by
  refine ⟨fun name h => ⟨rare ((hashed _ _ _ 112 _ _ digests.1 digests.2.1 digests.2.2.1).1 digests.2.2.2 name h) (nv_F ..), ?_⟩,
    rare ((hashed _ _ _ 112 _ _ running.1 running.2.1 running.2.2.1).2 _) (nv_F ..)⟩
  have c := correct.2 Unit (Crt.even 9 112) 136 (Real.sizes (2 ^ 48 / 9) 64) (.derived ()) name (Crt.exact_sets (9, 112) (by decide)).1
  refine ⟨c.errs, fun U due A => (c.gaps U due A).trans ?_⟩
  have s := Ruled.Witness.stuck_le (Real.sizes (2 ^ 48 / 9) 64) rfl rfl rfl
  have d : (card (Real.sizes (2 ^ 48 / 9) 64).D : ℝ) = 2 ^ 256 := by exact_mod_cast Real.card_bits 256
  calc _ ≤ 2 ^ 256 * (1 / 2 ^ 1300 : ℝ) := mul_le_mul d.le s (Ruled.Witness.stuck_nonneg ..) (by positivity)
    _ = _ := by rw [show 1300 = 256 + 1044 from rfl, pow_add]; field_simp
end Vrf.Symmetric.AnyKey.Witness
