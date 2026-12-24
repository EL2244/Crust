import TowerBytes.AttackerEveryAdvice
/-! FinYJoint at every real point (its own form names the points by an existential), and a depth c exists for each check. -/
open Classical
namespace TowerProofs.ByteImages.FTwoLanes.EndTheorem
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ τ ρ Ω : Type} [Fintype Ω] {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {i : (famA τ ρ adv).ι} {ptr : ReferenceVerifier.Tm → ℕ} {pa : Array Q → ℕ}
attribute [local irreducible] opn gs tLanes pinF Wins DownAA DownKA DownC aG aH aK chkAt in
theorem FinYBase {g : GSeal.ideal.Ω} {h : (wH i).Ω} {k : (wK i).Ω} (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f) {X Y} (f : Finds i X Y) (s : Small i X Y) (A : Ω → _) {q N c w : ℕ}
    (d : ∀ o, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) (A o) q) (e : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((famA τ ρ adv).t i).lf j).KP.ncall ≤ w) :
    let n := q + (N * c + N * N * (opn i.1).R.op.size + (N + N * ((N + N * (opn i.1).nb) * w)) * w); n ≤ 2 ^ 130 →
    (∀ o, (aG i ptr pa h k (A o)).Dp Any n ∧ (aH i ptr pa X g k (A o)).Dp Any n ∧ (aK i ptr pa X Y g h (A o)).Dp Any n) ∧
    (IH GSeal.ideal (¬ DownAA τ ρ adv ·) (fun o => GSeal.ideal.log g (aG i ptr pa h k (A o)) ∅) n → IH (wH i) (¬ (opn i.1).DownC _ ·) (fun o => (wH i).log h (aH i ptr pa X g k (A o)) ∅) n →
      IH (wK i) (¬ DownKA i ·) (fun o => (wK i).log k (aK i ptr pa X Y g h (A o)) ∅) n → (pr fun o => Wins i ptr pa X Y g h k (A o)) ≤
      n * (1 / 2 ^ 132) + n ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (n * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * n ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (n * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * n ^ 2 / 2 ^ 256))) := by
  intro n l
  refine ⟨fun o => ?_, fun a b c => ?_⟩
  · have := calls (ptr := ptr) (pa := pa) (g := g) (h := h) (k := k) s (d o) e
    exact ⟨this.1.le (by omega), this.2.1.le (by omega), this.2.2.le (by omega)⟩
  have F := FinA (τ := τ) (ρ := ρ) (adv := adv)
  have hb := (F.2.2.2 i).1 ∅ n (fun _ m => (Finset.notMem_empty _ m).elim) (fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim) (by simpa using l)
  have hc := (F.2.2.2 i).2.1 ∅ n k ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) (fun _ m => (Finset.notMem_empty _ m).elim) (by simpa using l)
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hb hc
  exact (pr_or fun c => wins (A c) f eg eh ek).trans (add_le_add (a.le (F.2.1 n)) ((pr_or fun _ => id).trans (add_le_add (b.le hb) (c.le hc))))
/-- some depth exists; no number -/
theorem dp_ex {A B β : Type} [Finite B] (p : OP A B β) : ∃ c, p.Dp Any c := by
  induction p with
  | ret => exact ⟨0, .ret trivial⟩
  | ask q k i => choose c z using i; obtain ⟨m, u⟩ := Finite.bddAbove_range c; exact ⟨m + 1, .ask fun y => (z y).le (u ⟨y, rfl⟩)⟩
#print axioms FinYBase
#print axioms dp_ex
end TowerProofs.ByteImages.FTwoLanes.EndTheorem
