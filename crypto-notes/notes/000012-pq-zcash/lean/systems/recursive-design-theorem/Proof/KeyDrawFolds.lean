import Proof.SingleCallSteps
import Proof.GameShares
/-! The folds, from the log at the key's draw. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut Option.instDecidableEq
namespace ReadStatement
open TowerProofs Rows RecursiveGate RecursiveVerifier.WholeMessageStep
open TowerProofs.BlakeCipher (ρ)
theorem tx_key {N : Lay} {C x L z} (h : N.Tx C x L z) : RecursiveVerifier.WholeMessageStep.w4 (ms z) 0 = N.key ∨ ∃ e, C e ∧ RecursiveVerifier.WholeMessageStep.w4 (ms e.1) 0 = N.key := by
  induction h with | start _ b => exact .inl b | more _ m _ _ i => exact .inr (i.elim (⟨_, m, ·⟩) id)
theorem last_anti {G : Rg} {B C} (s : ∀ e, B e → C e) (h : G.Last C) : G.Last B := ⟨fun c => h.1 (c.mono s), fun i m ks w k f => h.2 i m ks w (k.imp fun _ _ => Rg.Kid.mono s) (f.mono s)⟩
def Bf (G : Rg) (M : Finset (Wi × ChildLayoutSteps.Cell)) : Prop := ∃ h : G.Ok, (G.lr (G.k64 h)).R G.fV G.fT (1 / 2 ^ 184) M
theorem foldStep (w : World) : FoldStep := by
  have r := zero_le_one.trans TowerProofs.BlakeCipher.rho1
  refine (w.1 _ _ CipherLift.bun (fun _ => rfl) (fun D => CipherLift.sig.Col (· ∈ D) ∨ (fun _ => False) (CipherLift.W D)) (fun fl κ D => CipherLift.sig.Col (· ∈ D) ∨ Bf ((dec fl.tail).rg κ) (CipherLift.W D))
    (ρ * (1 / 2 ^ 179 + 1 / 2 ^ 152)) (ρ * (3105 / 2 ^ 256 + 4 / 2 ^ 256)) 2 (by positivity) (by positivity) (by simp [Sig.Col]) (lift_step (R := fun _ => False) (by positivity) (by positivity) fun _ _ _ => le_trans (Nat.cast_le.2 (card_le_card (t := ∅) fun _ m => (mf.1 m).2.elim)) (by rw [card_empty, Nat.cast_zero]; positivity))
    (fun fl κ => lift_step (R := Bf _) (by positivity) (by positivity) fun M x n => ?_) fun D fl n => ⟨(CipherLift.W D).biUnion fun e => {eW.symm (RecursiveVerifier.WholeMessageStep.w4 (ms e.1) 0), eW.symm (dg e)}, ?_, fun κ k => ?_⟩).mono ?_ (by norm_num [ρ]) (by norm_num [ρ])
  · by_cases h : ((dec fl.tail).rg κ).Ok; swap; · rw [filter_false_of_mem fun _ _ y => h y.1, card_empty, Nat.cast_zero]; positivity
    have c : (#((dec fl.tail).rg κ).ids.toFinset : ℝ) ≤ 16 := by exact_mod_cast (List.toFinset_card_le _).trans (by simp [Fl.rg, Rg.of, CompiledCircuits.DerivationTables.reg, CompiledCircuits.DerivationTables.ids])
    refine le_trans (Nat.cast_le.2 (card_le_card fun c m => mf.2 ⟨mem_univ _, (mf.1 m).2.2⟩)) ((Lr.fwd (by positivity) x fun y => n ⟨h, y⟩).trans ?_)
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))) (by positivity) <;> simp only [Rg.lr] <;> push_cast <;> linarith
  · exact (card_biUnion_le_card_mul _ _ 2 fun _ _ => card_le_two).trans (by have := CipherLift.W_card (n <| .inl ·); omega)
  · rintro (c | ⟨h, c | ⟨e, m, ⟨i, -, _, _, _, ⟨_, t, -⟩, -⟩ | c⟩⟩)
    exacts [n (.inl c), CipherLift.W_col (n <| .inl ·) c, have ⟨u, p, q⟩ := (tx_key t).elim (⟨e, m, ·⟩) id; k (mem_biUnion.2 ⟨u, p, q ▸ mem_insert_self ..⟩), k (mem_biUnion.2 ⟨e, m, c ▸ mem_insert_of_mem (mem_singleton_self _)⟩)]
  · rintro fl κ _ C ⟨h, n⟩ D ⟨ω, rfl, c, a, -⟩
    exact .inr ⟨h, by_contra fun y => n (last_anti (cf_res ω ▸ CipherLift.holdsB (B := (ofCu · ∈ C)) (CipherLift.shows c) fun u m => a (ofCu u) m) (Rg.last_of h y))⟩
#print axioms foldStep
end ReadStatement
