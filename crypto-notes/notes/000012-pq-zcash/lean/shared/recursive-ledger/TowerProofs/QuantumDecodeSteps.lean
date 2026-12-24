import TowerProofs.QuantumSqueeze
import TowerProofs.IdealOracleImages
/-! The three steps against quantum parties (compressed oracle, the mass bound): the mass of databases that do not decode. G: no further premise. H, K: the primitive as a random FUNCTION, squeezes through a sampler. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
open HashProofs.CompressedOracleModel Rows TowerField
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] {q u T : ℕ}
theorem db_fun {A B : Type} [Fintype A] [Fintype B] {D : A → Option B} {z c c'} (m : (z, c) ∈ db ∅ D) (m' : (z, c') ∈ db ∅ D) : c = c' := by simp only [db, empty_union, mem_filter] at m m'; exact Option.some.inj (m.2.symm.trans m'.2)
theorem rec_fun {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {sq : A → B → A ⊕ A} {J F D z c c'} (m : (z, c) ∈ record sq J F ∅ D) (m' : (z, c') ∈ record sq J F ∅ D) : c = c' := by
  unfold record at m m'
  have k : ∀ {c}, (z, c) ∈ (univ.filter J).image (fun u => (u, F u, F u)) → J z ∧ c = (F z, F z) := fun m => by obtain ⟨_, a, ⟨⟩⟩ := mem_image.1 m; exact ⟨(mem_filter.1 a).2, rfl⟩
  rcases mem_union.1 m with a | a <;> rcases mem_union.1 m' with b | b
  exacts [(k a).2.trans (k b).2.symm, absurd (k a).1 (rec_mem fitEmpty b).1, absurd (k b).1 (rec_mem fitEmpty a).1, by unfold dbF at a b; exact db_fun a b]
theorem GSeal.AllImagesLog.FM.knowQ {M : GSeal.AllImagesLog.FM} {α} {p : M.X → IOP _ _ _ α} {Φ} {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 0 ≤ ε) {Ψ : HashProofs.CompressedOracleModel.St In GSeal.Cell Hs} (r : HashProofs.CompressedOracleModel.Reach q u Ψ) (hT : q + u ≤ T) :
    mass (fun D => ¬ M.Know p Φ (db ∅ D)) Ψ ≤ 8 * T ^ 2 * (ε + T / 2 ^ 256) := by
  refine (mass_mono (fun D c => by_contra fun n => c fun x a ⟨r, y0, d, y, a1, a2, a3, a4, e⟩ => ?_) Ψ).trans ((rb_quantum GSeal.AllImagesLog.wt e0 (fun B x => M.fmt.bad_density (M.ver p) (fun x T a => Φ x ((M.N x.1).ins x.2 T) a) e0 B x) Sig.not_rb_empty r hT).2.trans (le_of_eq (by simp [div_eq_mul_inv])))
  obtain ⟨rest, suf, k⟩ := exacc (fun _ _ _ => db_fun) e [] [] ⟨fun z s e f => .start (a1.mono fun z y k => ent z y (.inl k)) (ent _ _ (.inr (by simp [jj, M.fi0])) a2) (a3.mono fun z y k => ent z y (.inl k))
    (ent _ _ (.inr (by simp [jj, sd, (M.N _).sid0])) a4) s f e, fun _ _ => rfl⟩ rfl
  exact ⟨_, .send k, M.fmt.readout (fun _ _ => id) n (fun m => FStmt.norm_safe m (s x) (.inl ⟨by omega, rfl, rfl⟩)) (.send k)⟩
theorem BlakeCipher.NF.rbQ {π n0 α} {N : BlakeCipher.NF π n0} {p : N.X → IOP _ _ _ α} {Φ ε η F} (e0 : 0 ≤ η) (S : Samp (BlakeCipher.sq π) F (N.Bad1 p Φ ε) η) {Ψ : HashProofs.CompressedOracleModel.St In (BlakeCipher.Cell π) Hs} (r : HashProofs.CompressedOracleModel.Reach q u Ψ) (hT : q + u ≤ T) :
    mass (fun D => (sig π).Rb (N.Bad1 p Φ ε) (record (BlakeCipher.sq π) (SqB π) F ∅ D)) Ψ ≤ 8 * T ^ 2 * (η + (2 + 3 * T) / 2 ^ 256) :=
  have k := S.rb (T := T) (BlakeCipher.wt π) e0 (fun _ _ _ _ => rfl) (SqB π) _ Sig.not_rb_empty
  (mass_mono (fun D => rec_strip fitEmpty (Evt.rb (BlakeCipher.wt π) _) (fun _ _ _ k => L1_none π (by rw [k]; rfl)) fun _ _ b k => bad1_cl _ _ b (by rw [k]; rfl)) Ψ).trans ((instability_bound _ k.2 (by positivity) k.1 r hT).trans (le_of_eq (by simp [div_eq_mul_inv])))
namespace SliceQuantum
/-- STEP G, all images, q quantum and u classical calls -/
theorem Fam.stepGQ (F : Fam) {Ψ : HashProofs.CompressedOracleModel.St In GSeal.Cell Hs} (r : HashProofs.CompressedOracleModel.Reach q u Ψ) (hT : q + u ≤ T) : mass (fun D => ¬ F.Know (db ∅ D)) Ψ ≤ 8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256) := by
  refine (mass_mono (fun D => mt fun k i R c u r => ?_) Ψ).trans (GSeal.AllImagesLog.FM.knowQ (M := F.M) (p := F.p) (Φ := fun x T a => ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 →
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) (F.s x.1 x.2.i) x.2.n x.2.L ((F.s x.1 x.2.i).lv T o) ((F.s x.1 x.2.i).md x.2.n x.2.L T o)) (fun x => (IOP.safe_bind _ _ _).mpr ?_) (by positivity) r hT)
  · obtain ⟨y, t, r⟩ := GSeal.ImagePinning.imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := ((F.ok i).2 x.i).run ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f a _ rfl rfl⟩
  · by_cases c : ((F.t x.1).gd x.2.i).adm x.2.n x.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) (((F.ok x.1).2 x.2.i).safe _ _ c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
variable (Hs T) in
/-- after q quantum and u classical calls of G, q + u <= T, the databases in E have mass at most b -/
def QG (E : TShort.LgShort → Prop) (b : ℝ) : Prop := ∀ q u (Ψ : HashProofs.CompressedOracleModel.St In GSeal.Cell Hs), HashProofs.CompressedOracleModel.Reach q u Ψ → q + u ≤ T → mass (fun D => E (db ∅ D)) Ψ ≤ b
theorem Fam.qg (F : Fam) {E} (i : ∀ D, E D → ¬ F.Know D) : QG Hs T E (8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256)) := fun _ _ Ψ r hT => (mass_mono (fun _ => i _) Ψ).trans (F.stepGQ r hT)
namespace TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
variable {t : TL} (h : t.Ok) {η : ℝ} (e0 : 0 ≤ η)
include h e0
theorem stepHQ {F} (S : Samp (BlakeCipher.sq t.π) F (t.NN.Bad1 t.p (fun x T o => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f o.1) (t.lz (t.vk x) (t.la x) (t.em x) (t.ln x T o))) (1 / 2 ^ 132)) η)
    {Ψ : HashProofs.CompressedOracleModel.St In (BlakeCipher.Cell t.π) Hs} (r : HashProofs.CompressedOracleModel.Reach q u Ψ) (hT : q + u ≤ T) : mass (fun D => ¬ t.KnowH (record (BlakeCipher.sq t.π) (SqB t.π) F ∅ D)) Ψ ≤ 8 * T ^ 2 * (η + (2 + 3 * T) / 2 ^ 256) := by
  refine (mass_mono (fun D c => by_contra fun n => c ?_) Ψ).trans (NF.rbQ e0 S r hT)
  refine ⟨TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩), fun x S a => ?_⟩
  obtain ⟨o, e, rfl⟩ := pass_ex h (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by obtain ⟨_, c⟩ := e; obtain ⟨_, c'⟩ := e'; cases u; cases u'; cases rec_fun m m'; exact v.symm.trans v')) a
  obtain ⟨tr, a, f⟩ := NF.know (fun x => by
    unfold p; split; swap; trivial
    have o := h.1.2 x ‹_›; exact IOP.Safe.mono (eps o.un.1) (fun T a _ => o.un.rows o.good.num.2.2.2.2.1) (clU_ok o.good)) (law_b fitEmpty) n x o e
  exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
theorem stepKQ (e : t.Same) : QK Hs ((N2 e).fmt.Bad (1 / 2 ^ 132) (fun f => FamilyFormats.up (t.lf f).tree) fun j => Lf.Φ (h.2 j j.2).1) η T (¬ KnowK h ·) (8 * T ^ 2 * (η + T / 2 ^ 256)) :=
  knowQK Hs t.hK (fun j => Lf.safe (h.2 j j.2).1) e0 fun _ => mt (knowK h)
/-- lane by lane -/
theorem stepKQ1 {j} (u : j < t.nL) : QK Hs ((t.lf j).N.fmt.Bad (1 / 2 ^ 132) (fun _ => FamilyFormats.up (t.lf j).tree) fun _ => Lf.Φ (h.2 j u).1) η T (¬ Lf.Know (h.2 j u).1 ·) (8 * T ^ 2 * (η + T / 2 ^ 256)) :=
  knowQK Hs Lf.hK (fun _ => Lf.safe (h.2 j u).1) e0 fun _ => mt (Lf.know _)
end TL
#print axioms Fam.stepGQ
#print axioms TL.stepHQ
#print axioms TL.stepKQ
end SliceQuantum
end TowerProofs
