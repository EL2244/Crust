import TowerBytes.StepKPlacing
import TowerBytes.EndTheoremBounds
/-! Images with margins 4, 8, 8 or more, in closed numbers; weight 1/2 at K if the two caps are not consecutive (gapped). -/
set_option maxRecDepth 20000
open Classical
theorem TowerProofs.Ideal.Rare.le {Qy Ent : Type} {I : TowerProofs.Ideal Qy Ent} {R D0 Q} {a b : ℝ} (h : I.Rare R D0 Q a) (l : a ≤ b) : I.Rare R D0 Q b := fun β A n => (h β A n).trans l
theorem TowerProofs.QB.le {X Y : Type} [Fintype X] [Fintype Y] {T} {E : (X → Option Y) → Prop} {e e' n : ℝ} (h : TowerProofs.QB T E e n) (l : e ≤ e') : TowerProofs.QB T E e' n :=
  ⟨fun H _ _ _ _ Ψ r u => (h.1 H _ _ Ψ r u).trans (by gcongr), fun H _ _ φ q a b c d => (h.2 H φ q a b c d).trans (by gcongr)⟩
theorem TowerProofs.SliceQuantum.Lf.QK1.le {T E e e'} (h : TowerProofs.SliceQuantum.Lf.QK1 T E e) (l : e ≤ e') : TowerProofs.SliceQuantum.Lf.QK1 T E e' := le_trans (@pr_mono _ (_) _ _ fun _ => mt fun u => @QB.le _ _ (_) (_) _ _ _ _ _ u (by gcongr)) h
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SliceQuantum TL Im
open SliceQuantum.Lf (κ0)
/-- steps in the cap of lane j -/
def cap (I : Im) (j : ℕ) : ℕ := let s := nlOf (shpLane I.m j) (sec I.m (7 + 11 * j)); s.nblk s.nc
def gapped (I : Im) : Bool := cap I 0 - 1 + 1 ≠ cap I 1 - 1 ∧ cap I 1 - 1 + 1 ≠ cap I 0 - 1
/-- the last steps of the two caps -/
def Ends (I : Im) (z : FamilyFormats.St) : Prop := FamilyFormats.IsStep κ0 z ∧ ∃ j < 2, FamilyFormats.jj κ0 z = cap I j - 1
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι)
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid shpLane sec opn in
theorem cap_eq {j} (l : j < 2) : (((famA τ ρ adv).t i).lf j).ncap = cap (opn i.1) j := (congrArg Lf.ncap (lf_eq _ j)).trans (by rw [min_eq_left (by omega)]; rfl)
attribute [local irreducible] cap opn tLanes in
theorem shown_cap (a : gapped (opn i.1) = true) : Shown i (Ends (opn i.1)) fun _ => () := by
  refine ⟨fun _ a => a.1, ?_, fun _ _ ⟨_, j, u, x⟩ ⟨_, k, v, y⟩ _ => ?_⟩
  · rintro ⟨⟨_, rfl⟩, j⟩ z s e; exact ⟨s, j, j.2, e.trans (congrArg (· - 1) (cap_eq _ j.2))⟩
  · have := of_decide_eq_true a; interval_cases j <;> interval_cases k <;> omega
noncomputable def cW (w : ℝ) (Q : ℝ) : ℝ := BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 136) + w * Q ^ 2 / 2 ^ 256)
attribute [local irreducible] opn gs tLanes pinF DownKU DownU DownI cids mG mH mK gapped okDisj QGB QHB Lf.QK1 in
/-- End in numbers, no set-up log -/
theorem FinMargins (c : cids (opn i.1) = true) (s : margins (opn i.1) = true) : let I := opn i.1; let t := (famA τ ρ adv).t i
    (∀ Q : ℕ, GSeal.ideal.Rare (¬ DownI i ·) ∅ Q (cG 4 Q) ∧ (ideal t.π (TL.hJ (hkA i))).Rare (¬ I.DownU t ·) ∅ Q (cH 8 Q) ∧ (FamilyFormats.ideal κ0 Lf.h0).Rare (¬ DownKU i ·) ∅ Q (cW (3 / 4) Q) ∧
    (gapped I = true → (FamilyFormats.wS κ0 Lf.h0 (Ends I)).Rare (¬ DownKU i ·) ∅ Q (cW (1 / 2) Q))) ∧
    ∀ T, QGB T (¬ DownI i ·) (1 / 2 ^ 132) ∧ t.QHB T (¬ I.DownU t ·) (1 / 2 ^ 136) ∧ Lf.QK1 T (¬ DownKU i ·) (1 / 2 ^ 136) := by
  obtain ⟨g, h, k⟩ := of_decide_eq_true s; have := zero_le_one.trans rho1; obtain ⟨_, _, _, o⟩ := i.2.el.2
  refine ⟨fun Q => ?_, fun T => ⟨(FinGraded.2.2.1 4 T).imp fun _ => mt fun z => z i g, (stepHB (x := 8) (hkA i) EndTheorem.n0 (fun y _ => h.trans (mH_le y)) (by omega)).imp fun _ => mt (downU o), ((FinGradedP i c).2 T).le (epsX (show 136 ≤ 128 + _ by omega))⟩⟩
  have e := fun {α} {p : α → Prop} (x : α) (m : x ∈ (∅ : Finset α)) => ((Finset.notMem_empty _ m).elim : p x)
  have y : ∀ {S} {C : Type} [Fintype C] [Nonempty C] {col : FamilyFormats.St → C}, Shown i S col → (FamilyFormats.wS κ0 Lf.h0 S).Rare (¬ DownKU i ·) ∅ Q (cW (1 - 1 / (2 * Fintype.card C)) Q) := fun p =>
    ((FinGradedP i c).1 p ∅ Q (fun _ => 1) ((Ideal.mem_con _).2 e) e).le (by rw [Finset.card_empty, Nat.cast_zero, zero_add, cW]; gcongr; exacts [one_le_two, by omega])
  refine ⟨(FinGraded.2.1 4 Q).imp fun _ => mt fun z => z i g, ((FinGradedN i c).1 ∅ Q e fun ⟨_, _, n, _⟩ => Finset.notMem_empty _ n).1.le ?_, (y (shownU_all _)).le (by norm_num), fun a => (y (shown_cap i a)).le (by norm_num)⟩
  rw [Finset.card_empty, Nat.cast_zero, zero_add, cH]; gcongr; exact one_le_two
set_option exponentiation.threshold 300 in
/-- K alone 2^128.20 (3/4), 2^128.49 (1/2); four steps and two collision terms at one budget 2^127.05, 2^127.10 -/
theorem bitsP : cW (3 / 4) (1.152 * 2 ^ 128) < 1 ∧ cW (1 / 2) (1.41 * 2 ^ 128) < 1 ∧ (let Q := 1.037 * 2 ^ 127; cG 4 Q + (cH 8 Q + cW (3 / 4) Q) + cC 140 Q + 2 * (Q ^ 2 / 2 ^ 257) < 1) ∧
    let Q := 1.074 * 2 ^ 127; cG 4 Q + (cH 8 Q + cW (1 / 2) Q) + cC 140 Q + 2 * (Q ^ 2 / 2 ^ 257) < 1 := by simp only [cG, cH, cW, cC, BlakeCipher.ρ]; norm_num
#print axioms FinMargins
#print axioms bitsP
end TowerProofs.ByteImages.FTwoLanes
