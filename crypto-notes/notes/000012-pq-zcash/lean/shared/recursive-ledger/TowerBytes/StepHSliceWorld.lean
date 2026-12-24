import TowerBytes.EndTheorem
/-! Step H in the slice world: a random function answers the batch's calls (all on the slice, by sl); real BLAKE3 is code beside it. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher.NF
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
theorem rfG0 {π n0 α} {N : NF π n0} {p : N.X → IOP (List K) (Cell0 n0) (List K) α} {Φ ε rd} (T : N.Tagged rd) (e0 : 0 ≤ ε) (c0 : #π.C0 ≤ 2 ^ 40) {D0} (h0 : ¬ N.RF p Φ ε D0) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130)
    {β} (A : OP In (In × Cell π) β) (hQ : ∀ ω, (A.calls ((idealG π).ans ω)).length ≤ Q) :
    (idealG π).PrC D0 (fun ω => N.RF p Φ ε ((idealG π).log ω A D0)) ≤ 1 ^ 2 * (Q * (ε + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) :=
  fine T (twoG π) rfl rfl le_rfl e0 c0 (fun q => .inl ⟨_, fun _ => rfl⟩) h0 q0 A hQ
end TowerProofs.BlakeCipher.NF
namespace TowerProofs.SliceQuantum.TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
theorem stepHF {t : TL} (h : t.Ok) {D0 : t.toBt.Lg} (o : ∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) (c : ¬ (sig t.π).Col (· ∈ D0)) {β : Type} {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((idealG t.π).ans ω)).length ≤ Q) :
    (idealG t.π).PrC D0 (fun ω => ¬ t.KnowH ((idealG t.π).log ω A D0)) ≤ 1 ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  refine (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c ?_).trans (NF.rfG0 (N := t.NN) (p := t.p) (Φ := fun x T o => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f o.1) (t.lz (t.vk x) (t.la x) (t.em x) (t.ln x T o)))
    (nf_tagged _ _ _ _ _ _ h.1.1.2) (by norm_num) ((Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by have := h.1.1.1; rw [Finset.card_univ, Fintype.card_fin, Finset.card_range]; omega)))
    (fun r => r.elim c fun ⟨e, m, b⟩ => b.elim (fun ⟨_, _, _, ⟨_, x, _⟩, _⟩ => (o e m).1 (isG (by rw [x.abs]; rfl))) (o e m).2) q0 A hQ)
  have g := Ideal.log_gr (idealG t.π) ω A D0 ((Ideal.mem_con _).1 m)
  refine ⟨TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩), fun x S a => ?_⟩
  obtain ⟨o, e, rfl⟩ := pass_ex h (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by rw [← v, ← v', ← g e m, ← g e' m', u, u'])) a
  obtain ⟨tr, a, f⟩ := NF.knowF (fun x => by
    unfold p; split; swap; trivial
    have o := h.1.2 x ‹_›; exact IOP.Safe.mono (eps o.un.1) (fun T a _ => o.un.rows o.good.num.2.2.2.2.1) (clU_ok o.good)) (lawG _ g) n x o e
  exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
end TowerProofs.SliceQuantum.TL
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SliceQuantum
theorem sl_slice {α f} : ∀ p : OP Rows.In Rows.Out α, ∀ c ∈ (sl p).calls f, c.1.ct.d = SlotProgramsModel.LF
  | .ret _ => nofun
  | .ask z k => by rw [sl]; split; exacts [List.forall_mem_cons.2 ⟨‹_›, sl_slice _⟩, sl_slice _]
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj in
theorem FinS {σ τ ρ : Type} (i : (fam σ τ ρ).ι) {Q : ℕ} (q : Q ≤ 2 ^ 130) : (idealG ((fam σ τ ρ).t i).π).Rare (¬ (opn i.1).DownC ((fam σ τ ρ).t i) ·) ∅ Q (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * Q ^ 2 / 2 ^ 256) :=
  have ⟨_, _, _, o⟩ := i.2.choose_spec.el.2; Ideal.rare _ (fun _ => mt (Im.downH o)) fun A a => (TL.stepHF (hk i) (fun _ m => (notMem_empty _ m).elim) (fun ⟨_, _, m, _⟩ => (notMem_empty _ m).elim) (by simpa using q) A a).trans (by simp)
#print axioms FinS
end TowerProofs.ByteImages.FTwoLanes
