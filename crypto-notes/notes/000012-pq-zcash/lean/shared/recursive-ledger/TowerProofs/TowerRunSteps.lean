import TowerProofs.WrapUnderOracle
import TowerProofs.SetupSteps
import TowerProofs.QuantumDecodeSteps
import TowerProofs.RunBounds
/-! The steps of the tower at every moment of a run, given the set-up calls; the ranks against quantum parties. -/
set_option maxRecDepth 20000
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
attribute [-instance] TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
theorem TowerProofs.Ideal.rare0 {Y E : Type} (I : TowerProofs.Ideal Y E) (R : Finset E → Prop) {Q b} (h : ∀ A : TowerProofs.OP Y E Unit, (∀ ω, (A.calls (I.ans ω)).length ≤ Q) → I.Pr (fun ω => R (I.log ω A ∅)) ≤ b) : I.Rare R ∅ Q b :=
  I.rare (fun _ => id) fun A a => (I.PrC_empty _).trans_le (h A a)
namespace TowerProofs.SliceQuantum.TU
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt TL
open Rgs (dK0)
variable {t : TU} (h : t.Ok)
/-- BLAKE3's cipher ideal, both directions; D0 = calls off the slices, with no collision and no zero digest -/
def RareB (E : t.toBt.Lg → Prop) : Prop := ∀ D0 Q, (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ BlakeCipher.Zero t.π e) → ¬ (sig t.π).Col (· ∈ D0) → #D0 + Q ≤ 2 ^ 130 →
  (ideal t.π (TL.hJ h.1)).Rare E D0 Q (ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256))
theorem rareB {α} {p : Fin (t.n + 1) → IOP _ _ _ α} {Φ E} (s : ∀ x, (p x).Safe (1 / 2 ^ 132) (Φ x) [])
    (k : ∀ D (F : Rows.In → BlakeCipher.Cell t.π), (∀ e ∈ D, F e.1 = e.2) → Inj (prim t.π (· ∈ D)) → t.NN.Know p Φ D → ¬ E D) : RareB h E := fun D0 Q o c q => Ideal.rare _ (fun _ => id) fun A a => by
  refine (Ideal.PrC_mono _ fun ω m c => by_contra fun n => ?_).trans (NF.rfC0 (N := t.NN) (p := p) (Φ := Φ) (nf_tagged _ _ _ _ _ _ h.1.1.1.2) (by norm_num) (c0 h) _
    (fun r => r.elim c fun ⟨e, m, b⟩ => b.elim (fun ⟨_, _, _, ⟨_, x, _⟩, _⟩ => (o e m).1 (isG (by rw [x.abs]; rfl))) (o e m).2) q A a)
  have g := Ideal.log_gr (ideal t.π (TL.hJ h.1)) ω A D0 ((Ideal.mem_con _).1 m)
  exact k _ _ g (TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩)) (NF.knowF s (law _ _ g) n) c
def ΦN (t : TU) (x : Fin (t.n + 1)) (T : List (Tab (List TowerField.K))) (o : Rgs.OM) : Prop := ∀ N, words dK0 (t.f x) o.2.1 = two N → t.Mid RealB (x, t.clU x T o, N)
include h in
theorem knowN {D : t.toBt.Lg} (g : ∀ z y y', prim t.π (· ∈ D) (z, y) → prim t.π (· ∈ D) (z, y') → y = y') (j : Inj (prim t.π (· ∈ D))) (k : t.NN.Know t.pM t.ΦN D) : t.KnowN D :=
  ⟨j, fun x N b a => have ⟨o, e, s⟩ := passN_ex h b g a; have ⟨tr, a, f⟩ := k x o e; ⟨_, ⟨tr, o, a, s, rfl⟩, f N s⟩⟩
/-- below the wrap: a rank (used once a rank; KnowN is the premise of pool), the batch, the leaves -/
def Steps : Prop := RareB h (fun D => ¬ (t.KnowN D ∧ ∀ j, t.Down j D)) ∧ RareB h (¬ t.DownB ·) ∧
  ∀ (β : Type) (A : OP _ _ β) (Z : Finset FamilyFormats.St) (g : FamilyFormats.St → FamilyFormats.St) (Q : ℕ), (∀ j < t.nL, ∀ z ∈ Z, FamilyFormats.kind (t.lf j).κ z = 0 ∨ 4 < FamilyFormats.kind (t.lf j).κ z) → #Z + Q ≤ 2 ^ 130 → (∀ P, (A.calls (SliceQuantum.pair P)).length ≤ Q) →
    PrP (fun P => ∀ z ∈ Z, P z = g z) (fun P => ¬ TLanes.DownP (t := t.tLanes) h.1 ⟨β, A, Z, P⟩) ≤ t.nL * NF.b1 (1 / 2 ^ 132) (1 / 2) (#Z + Q)
theorem steps : Steps h := ⟨rareB h (safeN h) fun _ _ g j k n => have k := knowN h (fnl g) j k; n ⟨k, (down h · k)⟩,
  fun _ _ o c q => Ideal.rare _ (fun _ => mt (downB h)) (stepH0 h.1 o c q), fun _ A Z g _ => TLanes.stepP (t := t.tLanes) _ A Z g⟩
theorem stepW (h : t.OkW) : RareB h.1 (¬ t.DownW ·) :=
  rareB h.1 (p := t.pW) (Φ := t.ΦW) (fun x => by unfold pW; split; exacts [safeW h.1 _ (by show 4096 ≤ 1 + 4 * 1024; omega) ‹_›, trivial]) fun _ _ g _ k n => n (downW h g k)
include h
theorem Gw.rare (w : t.Gw) (Q : ℕ) : GSeal.ideal.Rare (¬ w.Down ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) := GSeal.ideal.rare0 (¬ w.Down ·) (w.step h)
open HashProofs.CompressedOracleModel in
/-- a rank, q quantum and u classical calls; the slice as a random function, squeezes through a sampler (as stepHQ) -/
theorem stepNQ {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] {q u T : ℕ} {η : ℝ} (e0 : 0 ≤ η) {F} (S : Samp (BlakeCipher.sq t.π) F (t.NN.Bad1 t.pM t.ΦN (1 / 2 ^ 132)) η)
    {Ψ : HashProofs.CompressedOracleModel.St Rows.In (BlakeCipher.Cell t.π) Hs} (r : HashProofs.CompressedOracleModel.Reach q u Ψ) (hT : q + u ≤ T) : mass (fun D => ¬ t.KnowN (record (BlakeCipher.sq t.π) (SqB t.π) F ∅ D)) Ψ ≤ 8 * T ^ 2 * (η + (2 + 3 * T) / 2 ^ 256) :=
  (mass_mono (fun D c => by_contra fun n => c (knowN h (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by obtain ⟨_, c⟩ := e; obtain ⟨_, c'⟩ := e'; cases u; cases u'; cases rec_fun m m'; exact v.symm.trans v'))
    (TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩)) (NF.know (safeN h) (law_b fitEmpty) n))) Ψ).trans (NF.rbQ e0 S r hT)
#print axioms steps
#print axioms stepW
#print axioms Gw.rare
#print axioms stepNQ
end TowerProofs.SliceQuantum.TU
