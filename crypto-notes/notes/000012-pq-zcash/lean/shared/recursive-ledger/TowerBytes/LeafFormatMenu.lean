import TowerBytes.QuantumFunctionSteps
/-! The one-cid lemma for a MENU of leaf formats (several images): the round error is not multiplied, the named digests are. Quantum form. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.SliceQuantum.Lf
open HashProofs.CompressedOracleModel TowerField Rows TowerProofs.BlakeCipher FamilyFormats
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {ι : Type} [Fintype ι] (l : ι → Lf) (Bad : ∀ j, Log FamilyFormats.St (FamilyFormats.Cell (l j).κ) → FamilyFormats.St × FamilyFormats.Cell (l j).κ → Prop)
abbrev κ0 : FamilyFormats.Par := ⟨false, 63, ∅, 0⟩
def Rm (D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0)) : Prop := ∃ j, (FamilyFormats.sig (l j).κ).Rb (Bad j) D
def Nm (B : Log FamilyFormats.St (FamilyFormats.Cell κ0)) (n : FamilyFormats.St × FamilyFormats.Cell κ0) : Prop := ¬ (FamilyFormats.sig κ0).Col B ∧ ∃ j, Bad j ((FamilyFormats.sig (l j).κ).Reach B ((FamilyFormats.sig (l j).κ).W n.1)) n
theorem evtm : Evt (FamilyFormats.sig κ0) (Rm l Bad) (fun D => Nm l Bad (· ∈ D)) (fun D x => univ.biUnion fun j => ((FamilyFormats.sig (l j).κ).L1 D x : Finset Rows.D)) (Fintype.card ι) 0 where
  card D x := card_biUnion_le.trans ((sum_le_card_nsmul _ _ (#D) fun j _ => (Sig.L1_card (FamilyFormats.wt (l j).κ).hw (FamilyFormats.wt (l j).κ).h0 D x).trans (by omega)).trans (by simp))
  into D n g := fun ⟨j, r⟩ => or_iff_not_imp_left.2 fun u => ⟨fun c => u ⟨j, .inl c⟩, j, ((Sig.flip (σ := FamilyFormats.sig (l j).κ) fun m => g (mem_biUnion.2 ⟨j, mem_univ _, m⟩)).1 r).resolve_left fun x => u ⟨j, x⟩⟩
  keep D n g := fun ⟨j, r⟩ => ⟨j, (Sig.flip (σ := FamilyFormats.sig (l j).κ) fun m => g (mem_biUnion.2 ⟨j, mem_univ _, m⟩)).2 (.inl r)⟩
variable {l} (h : ∀ j, (l j).Ok) (ne : Injective fun j => (l j).cid) {x T : ℕ} (u : ∀ j, x ≤ 4 + (l j).nl.mx) (v : x ≤ 12)
include h ne u v
theorem menu : (pr fun F => ¬ QB T (fun D => let D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0) := record (FamilyFormats.sq κ0) (SqK κ0) F ∅ D; ¬ ∀ j, KnowU (h j) D) ((1 + 1 / 2 ^ 10) * (1 / 2 ^ (128 + x))) ((Fintype.card ι * T) / 2 ^ 256)) ≤ 1 / 2 ^ 257 := by
  let B := fun j => (l j).N.fmt.Bad (1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (l j).tree) fun _ => Φ8 (h j)
  have E := evtm l B
  have w : ∀ {l : Lf} {z}, SqK l.κ z → ¬ FamilyFormats.Wf l.κ z := fun k w => by have := w.1.2; rw [k] at this; omega
  have one : ∀ C z, (#{y | Nm l B C (z, y)} : ℝ) ≤ 1 / 2 ^ (128 + x) * Fintype.card (FamilyFormats.Cell κ0) := fun C z => by
    by_cases a : ∃ y, Nm l B C (z, y)
    · obtain ⟨_, c, j, a⟩ := a; obtain ⟨_, _, t⟩ := bad_tx (π := (l j).κ) (N := (l j).N) a
      refine le_trans (Fmt.card_mono fun y ⟨_, i, b⟩ => ?_) (by convert (l j).N.fmt.bad_density (ε := 1 / 2 ^ (128 + x)) (fun _ => FamilyFormats.up (l j).tree) (fun _ => Φ8 (h j)) (by positivity) ((FamilyFormats.sig (l j).κ).Reach C ((FamilyFormats.sig (l j).κ).W z)) z)
      obtain ⟨_, _, t'⟩ := bad_tx (π := (l i).κ) (N := (l i).N) b
      cases ne (Tx.uniq c (Tx.alt (π := κ0) (C := {(l i).cid}) (h := (l i).hd) t') (Tx.alt (π := κ0) (C := {(l j).cid}) (h := (l j).hd) t)).1; exact b
    · rw [filter_false_of_mem fun y _ m => a ⟨y, m⟩, card_empty, Nat.cast_zero]; positivity
  refine qb_cap (room (n := 0) v le_rfl (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ 10) E (FamilyFormats.wt _) (by positivity) (by positivity) (by norm_num) (by positivity) ksq_shape one (fun _ _ _ _ => rfl) (FamilyFormats.cardK _) (room (d := 10) v le_rfl (by dsimp only; omega)).1 (SqK κ0))
  rw [Nat.cast_zero, zero_add, mul_one_div (_ * _)] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b j => ?_
  · unfold dbF; simpa [db, Rm] using fun j => Sig.not_rb_empty
  replace b := mt (rec_strip fitEmpty E (fun _ _ _ k f m => have ⟨i, _, m⟩ := mem_biUnion.1 m; FamilyFormats.L1_none (l i).κ (w k) f m) fun _ _ ⟨_, i, _, _, _, c, _⟩ k => w (l := l i) k ((l i).N.chain_w c).1) b
  exact knowU _ fun f a e => (e.acc (π := (l j).κ) Lf.hK (law_k (κ := κ0) fitEmpty)).imp fun _ k => ⟨k, (l j).N.fmt.readout (ver := fun _ => FamilyFormats.up (l j).tree) (fun _ _ => id) (fun y => b ⟨j, y⟩) (FamilyFormats.up_safe (safeY (h j) (u j)).2) k⟩
#print axioms menu
end TowerProofs.SliceQuantum.Lf
