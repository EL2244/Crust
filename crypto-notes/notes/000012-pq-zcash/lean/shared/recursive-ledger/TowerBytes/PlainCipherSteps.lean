import TowerBytes.EndTheorem
import TowerProofs.PlainFirstStep
/-! Steps H and K in plain words: one uniform cipher, one uniform permutation, asked both ways; the log holds every pair that the party has seen. -/
open Finset Classical
theorem TowerProofs.FamilyFormats.perm_unif (π : TowerProofs.FamilyFormats.Par) (hJ) : TowerProofs.IOP.Bal 1 (fun ω : (ideal π hJ).Ω => fun _ : Unit => ω none) := (bal_restrict (V := Equiv.Perm St) (fun _ : Unit => none) fun _ _ _ => rfl).equiv (.refl _) (.refl _)
theorem TowerProofs.Ideal.ever_end {Qy Ent α : Type} (I : TowerProofs.Ideal Qy Ent) {R : Finset Ent → Prop} (ω) (A : TowerProofs.OP Qy Ent α) : ∀ D, R (I.log ω A D) → I.Ever R ω A D := by
  induction A with
  | ret => exact fun _ => id
  | ask _ _ ih => exact fun _ r => .inr (ih _ _ r)
namespace TowerProofs.SliceQuantum
open FamilyFormats Leaf
variable (κ : FamilyFormats.Par) (hK : κ.J + 1 ≤ 2 ^ 16) {β : Type} (A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.St) β)
noncomputable def liftK : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.St) β → OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell κ) β
  | .ret a => .ret a
  | .ask q k => .ask q fun e => liftK (k (epsilon fun g => Shows κ e g ∧ (q = .inl g.1 ∨ q = .inr g.2)))
theorem liftK_ok (ω : (FamilyFormats.ideal κ hK).Ω) : ((liftK κ A).calls ((FamilyFormats.ideal κ hK).ans ω)).length = (A.calls (pair (ω none))).length ∧ ∀ D g, seen A (ω none) g → prim κ (· ∈ (FamilyFormats.ideal κ hK).log ω (liftK κ A) D) g := by
  induction A with
  | ret => exact ⟨rfl, nofun⟩
  | ask q k ih =>
    have s : Shows κ ((FamilyFormats.ideal κ hK).ans ω q) (pair (ω none) q) ∧ (q = .inl (pair (ω none) q).1 ∨ q = .inr (pair (ω none) q).2) := by
      cases q; exacts [⟨shows_fwd _ _ ω _, .inl rfl⟩, ⟨⟨rfl, (cell_own _ hK ω _).trans (Equiv.apply_symm_apply ..)⟩, .inr rfl⟩]
    have e : (epsilon fun g => Shows κ ((FamilyFormats.ideal κ hK).ans ω q) g ∧ (q = .inl g.1 ∨ q = .inr g.2)) = pair (ω none) q := by
      have := epsilon_spec (p := fun g => Shows κ ((FamilyFormats.ideal κ hK).ans ω q) g ∧ (q = .inl g.1 ∨ q = .inr g.2)) ⟨_, s⟩
      generalize epsilon (α := FamilyFormats.St × FamilyFormats.St) _ = g at this
      have y : g.2 = ω none g.1 := by rw [← cell_own κ hK, ← this.1.1]; exact this.1.2.symm.trans (congrFun (congrArg Prod.fst ((FamilyFormats.ideal κ hK).gr_ans ω q)).symm _)
      obtain rfl | rfl := this.2; exacts [Prod.ext rfl y, Prod.ext ((Equiv.eq_symm_apply _).2 y.symm) rfl]
    refine ⟨by simp only [liftK, OP.calls, e, List.length_cons, (ih _).1], fun D g ⟨c, m, x⟩ => ?_⟩
    obtain rfl | m := List.mem_cons.1 m
    · exact ⟨_, (FamilyFormats.ideal κ hK).calls_log ω (liftK κ (.ask q k)) D _ (.head _), x ▸ s.1⟩
    · simp only [liftK, Ideal.log, e]; exact (ih _).2 _ g ⟨c, m, x⟩
theorem plainK {i : Fintype (Unit → Pm)} {R : Finset (FamilyFormats.St × FamilyFormats.Cell κ) → Prop} {Q b} (h : (FamilyFormats.ideal κ hK).Rare (¬ R ·) ∅ Q b) (a : ∀ P, (A.calls (pair P)).length ≤ Q) :
    PrU (fun P : Unit → Pm => ¬ ∃ ω : (FamilyFormats.ideal κ hK).Ω, ω none = P () ∧ let D := (FamilyFormats.ideal κ hK).log ω (liftK κ A) ∅; (∀ g, seen A (P ()) g → prim κ (· ∈ D) g) ∧ R D) ≤ b := by
  have u := perm_unif κ hK
  have k := h _ (liftK κ A) fun ω => (liftK_ok κ hK A ω).1.trans_le (a _)
  rw [Ideal.PrC_empty] at k
  have : Nonempty (FamilyFormats.ideal κ hK).Ω := ⟨fun _ => 1⟩
  exact (PrU_le (FamilyFormats.ideal κ hK) (π := fun ω _ => ω none) (by convert u) _).trans ((Ideal.Pr_mono _ fun ω n => Ideal.ever_end _ ω _ _ fun r => n ⟨ω, rfl, (liftK_ok κ hK A ω).2 _, r⟩).trans k)
end TowerProofs.SliceQuantum
namespace TowerProofs.BlakeCipher
open Rows (In Out)
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
theorem plainH {π hJ β} {R : Finset (In × Cell π) → Prop} {Q b} (h : (ideal π hJ).Rare (¬ R ·) ∅ Q b) (A : OP Qc (In × Out) β) (a : ∀ C, (A.calls (pair C)).length ≤ Q) :
    PrU (fun C : Cph => ¬ ∃ ω, cph π hJ ω = C ∧ let D := (ideal π hJ).log ω (up π A) ∅; (∀ c ∈ A.calls (pair C), prim π (· ∈ D) c.2) ∧ R D) ≤ b :=
  (PrU_le _ (cph_unif π hJ) _).trans ((Ideal.Pr_mono _ fun ω n => Ideal.ever_end _ ω _ _ fun r => n ⟨ω, rfl, (up_ok π hJ ω A).2 _, r⟩).trans (Ideal.PrC_empty .. ▸ h _ _ fun ω => (up_ok π hJ ω A).1 ▸ a _))
end TowerProofs.BlakeCipher
#print axioms TowerProofs.SliceQuantum.plainK
#print axioms TowerProofs.BlakeCipher.plainH
