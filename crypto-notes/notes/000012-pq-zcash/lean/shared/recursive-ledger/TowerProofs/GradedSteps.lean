import TowerProofs.SetupSteps
import TowerProofs.QuantumDecodeSteps
import TowerProofs.OneLiveLane
import TowerProofs.RunBounds
import TowerProofs.SearchMassBound
/-! The steps by level: each level at its own margin, e = 2^-(128 + x). -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
section
open TowerProofs Rows TowerField
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
theorem TowerProofs.GSeal.AllImagesLog.FM.knowB {M : GSeal.AllImagesLog.FM} {α} {p : M.X → IOP _ _ _ α} {Φ} {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 0 ≤ ε) (T : ℕ) : QB T (fun D => ¬ M.Know p Φ (db ∅ D)) ε (T / 2 ^ 256) := by
  refine QB.imp (by simpa [div_eq_mul_inv] using rb_qb (T := T) GSeal.AllImagesLog.wt e0 fun B x => M.fmt.bad_density (M.ver p) (fun x T a => Φ x ((M.N x.1).ins x.2 T) a) e0 B x) fun D c => by_contra fun n => c fun x a ⟨r, y0, d, y, a1, a2, a3, a4, e⟩ => ?_
  obtain ⟨rest, suf, k⟩ := exacc (fun _ _ _ => db_fun) e [] [] ⟨fun z s e f => .start (a1.mono fun z y k => ent z y (.inl k)) (ent _ _ (.inr (by simp [jj, M.fi0])) a2) (a3.mono fun z y k => ent z y (.inl k))
    (ent _ _ (.inr (by simp [jj, sd, (M.N _).sid0])) a4) s f e, fun _ _ => rfl⟩ rfl
  exact ⟨_, .send k, M.fmt.readout (fun _ _ => id) n (fun m => FStmt.norm_safe m (s x) (.inl ⟨by omega, rfl, rfl⟩)) (.send k)⟩
namespace TowerProofs.FamilyFormats
variable {π : Par} {B B' : Log St St} (k : π.kf = false) (s : ∀ z y, d4 z 21 = ⟨0, 0, 0, 0⟩ → B (z, y) → B' (z, y))
include k s
theorem Cn.nar {i j u d} (h : Cn π B i j u d) : Cn π B' i j u d := by
  induction h with
  | first a b m => exact .first a b (s _ _ (a.2 k) m)
  | next _ a b m ih => exact .next ih a b (s _ _ (a.2 k) m)
theorem Path.nar {nb i w h d} (p : Path π B nb i w h d) : Path π B' nb i w h d := by
  induction p with
  | col c e => exact .col (c.nar k s) e
  | node _ a b m ih => exact .node ih a b (s _ _ (a.2 k) m)
/-- the leaf's run reads the oracle only on states with zero capacity -/
theorem Ex.nar {α} {N : KFm π} {f} {p : IOP St (Cell0 π) (List K) α} {st zs rts a} (h : Ex B N f p st zs rts a) : Ex B' N f p st zs rts a := by
  induction h with
  | ret => exact .ret
  | step a b m e _ ih => exact .step a b (s _ _ (a.1.2 k) m) e fun c g => ih c ⟨g.1, fun j y u => g.2 j y (s _ _ (by unfold seed TL; rw [k]; rfl) u)⟩
  | free m _ ih => exact .free m ih
  | read a b c p _ ih => exact .read a b c (p.nar k s) ih
omit k s
/-- B is asked on states with zero capacity only; all other calls are unconstrained -/
def zc (B : Log St St) (g : St × St) : Prop := d4 g.1 21 = ⟨0, 0, 0, 0⟩ → B g
end TowerProofs.FamilyFormats
/-- G's cells are a random function -/
def TowerProofs.SliceQuantum.QGB (T : ℕ) (E : SliceQuantum.TShort.LgShort → Prop) (e : ℝ) : Prop := QB T (fun D => E (db ∅ D)) e (T / 2 ^ 256)
end
namespace TowerProofs.SliceQuantum
open HashProofs.CompressedOracleModel
theorem QGB.imp {T e} {E P : TShort.LgShort → Prop} (h : QGB T P e) (g : ∀ D, E D → P D) : QGB T E e := QB.imp h fun _ => g _
namespace Fam
open GSeal GSeal.ImagePinning AllImagesLog ReferenceVerifier SlotProgramsModel
variable (F : Fam) (S : F.ι → Prop)
/-- Know for the images in S -/
def KnowS (D : TShort.LgShort) : Prop := ∀ i, S i → ∀ (R : (F.t i).St → Prop) (c : Rows.D → P), (∀ d, (c d).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.PassAt (prim (· ∈ D)) ⟨i, x⟩ d) → (fdP (F.m i) c).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.Got D ⟨i, x⟩
/-- one event for all images whose formats have margin x; classical and quantum -/
theorem stepGX {x} (l : ∀ i, S i → ∀ j, Law (F.t i).toTL ((F.t i).gd j) (F.s i j) x) : (∀ Q, ideal.Rare (¬ F.KnowS S ·) ∅ Q (Q * (1 / 2 ^ (128 + x)) + Q ^ 2 / 2 ^ 257)) ∧
    ∀ T, QGB T (¬ F.KnowS S ·) (1 / 2 ^ (128 + x)) := by
  let Φ := fun (x : F.M.X) T (a : Σ x : F.M.X, List TowerField.K × (F.s x.1 x.2.i).O) => S x.1 ∧ ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 →
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) (F.s x.1 x.2.i) x.2.n x.2.L ((F.s x.1 x.2.i).lv T o) ((F.s x.1 x.2.i).md x.2.n x.2.L T o)
  have a : ∀ y, (F.p y).Safe (1 / 2 ^ (128 + x)) (Φ y) [] := fun y => (IOP.safe_bind _ _ _).mpr <| by
    by_cases c : S y.1 ∧ ((F.t y.1).gd y.2.i).adm y.2.n y.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) ((l y.1 c.1 y.2.i).safe _ _ c.2)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
  have b : ∀ D, F.M.Know F.p Φ D → F.KnowS S D := fun D k i s R c u r => by
    obtain ⟨y, t, r⟩ := imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := ((F.ok i).2 x.i).run ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f ⟨s, a⟩ _ rfl rfl⟩
  exact ⟨fun Q => Ideal.rare _ (fun D => mt (b D)) fun A q => Ideal.PrC_empty .. ▸ FM.knowM a (by positivity) A q, fun T => QGB.imp (P := (¬ F.M.Know F.p Φ ·)) (FM.knowB a (by positivity) T) fun D => mt (b D)⟩
end Fam
namespace TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
variable {t : TL} (h : t.Ok) {x : ℕ}
variable (t) in
abbrev ΦH := fun (x : Fin (t.n + 1)) T o => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f (Prod.fst o)) (t.lz (t.vk x) (t.la x) (t.em x) (t.ln x T o))
include h
theorem safeH (l : ∀ y, t.bat y → x ≤ (t.vk y).f.X) (y) : (t.p y).Safe (1 / 2 ^ (128 + x)) (t.ΦH y) [] := by
  unfold p; split; swap; trivial
  have o := h.1.2 y ‹_›; exact IOP.Safe.mono (epsX (Nat.add_le_add_left (l y ‹_›) _)) (fun T a _ => o.un.rows o.good.num.2.2.2.2.1) (clU_ok o.good)
theorem knowH_of {D : t.toBt.Lg} (fn : ∀ e ∈ D, ∀ e' ∈ D, e.1 = e'.1 → e = e') (c : ¬ (sig t.π).Col (· ∈ D)) (n : ∀ e ∈ D, ¬ Zero t.π e) (k : t.NN.Know t.p t.ΦH D) : t.KnowH D := by
  refine ⟨TShort.injDigest_of (t := ⟨t.toNt, 0, nofun, nofun, nofun⟩) c fun e m x => n e m (.inr x), fun x S a => ?_⟩
  obtain ⟨o, e, rfl⟩ := pass_ex h (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by cases fn e m e' m' (u.trans u'.symm); exact v.symm.trans v')) a
  obtain ⟨tr, a, f⟩ := k x o e
  exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
theorem cc0 : #t.π.C0 ≤ 2 ^ 40 := (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by have := h.1.1.1; rw [card_univ, Fintype.card_fin, card_range]; omega))
/-- the cipher asked both ways, or a random function on the slice; set-up calls D0 given -/
theorem stepHX (l : ∀ y, t.bat y → x ≤ (t.vk y).f.X) (u : x ≤ 40) {D0 : t.toBt.Lg} (o : ∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) (c : ¬ (sig t.π).Col (· ∈ D0)) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) :
    (ideal t.π (hJ h)).Rare (¬ t.KnowH ·) D0 Q (ρ ^ 2 * (Q * (1 / 2 ^ (128 + x) + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256)) ∧
    (idealG t.π).Rare (¬ t.KnowH ·) D0 Q (1 ^ 2 * (Q * (1 / 2 ^ (128 + x) + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256)) := by
  have h0 : ¬ t.NN.RF t.p t.ΦH (1 / 2 ^ (128 + x)) D0 := fun r => r.elim c fun ⟨e, m, b⟩ => b.elim (fun ⟨_, _, _, ⟨_, x, _⟩, _⟩ => (o e m).1 (isG (by rw [x.abs]; rfl))) (o e m).2
  have k : ∀ D, (∀ e ∈ D, ∀ e' ∈ D, e.1 = e'.1 → e = e') → BlakeCipher.Law t.π (· ∈ D) → ¬ t.KnowH D → t.NN.RF t.p t.ΦH (1 / 2 ^ (128 + x)) D := fun D a b c => by_contra fun n =>
    c (knowH_of h a (fun c => n (.inl c)) (fun e m x => n (.inr ⟨e, m, .inr x⟩)) (NF.knowF (safeH h l) b n))
  have T := nf_tagged t.fd t.inj id Function.injective_id t.ro t.tbl h.1.1.2
  refine ⟨Ideal.rare _ (fun _ => id) fun A a => (Ideal.PrC_mono _ fun ω m => ?_).trans (NF.rfC0 T (epsX (by omega)) (cc0 h) _ h0 q0 A a),
    Ideal.rare _ (fun _ => id) fun A a => (Ideal.PrC_mono _ fun ω m => ?_).trans (NF.fine T (twoG t.π) rfl rfl le_rfl (by positivity) (cc0 h) (fun q => .inl ⟨_, fun _ => rfl⟩) h0 q0 A a)⟩
  · have g := Ideal.log_gr (ideal t.π (hJ h)) ω A D0 ((Ideal.mem_con _).1 m)
    exact k _ (fun e m e' m' u => Prod.ext u (by rw [← g e m, ← g e' m', u])) (law _ _ g)
  · have g := Ideal.log_gr (idealG t.π) ω A D0 ((Ideal.mem_con _).1 m)
    exact k _ (fun e m e' m' u => Prod.ext u (by rw [← g e m, ← g e' m', u])) (lawG _ g)
omit h in
theorem _root_.TowerProofs.SliceQuantum.Lf.safeY {l : Lf} (h : l.Ok) (u : x ≤ 4 + l.nl.mx) : l.tree.Safe (1 / 2 ^ (128 + x)) (Lf.Φ h) [] ∧ l.tree.Safe (1 / 2 ^ (128 + x)) (Lf.Φ8 h) [] :=
  ⟨IOP.Safe.mono (epsX (by omega)) (fun _ _ _ z => z) (Lf.safeX h), IOP.Safe.mono (epsX (by omega)) (fun _ _ _ z => z) (Lf.safeSliceX h)⟩
omit h in
/-- KnowBlock on the slice of zero capacity -/
def _root_.TowerProofs.SliceQuantum.Lf.KnowU {l : Lf} (h : l.Ok) (D : l.Lg) : Prop := ∀ y ln, l.Row (FamilyFormats.zc (FamilyFormats.prim l.κ (· ∈ D))) y ln → ∃ w, Lf.Dec h D w ∧ l.Cell y w ∧ ∀ i < 8, i < l.nl.xq → w (l.o + (8 + i)) = ln (16 + 2 * i)
omit h in
theorem _root_.TowerProofs.SliceQuantum.Lf.knowU {l : Lf} (h : l.Ok) {D} (k : l.N.Know (fun _ => l.tree) (fun _ => Lf.Φ8 h) D) : Lf.KnowU h D := fun y _ r =>
  have ⟨_, x, z⟩ := r.ex8 h; have ⟨tr, a, f⟩ := k () _ (x.nar rfl fun _ _ c u => u c); ⟨_, ⟨tr, _, a, rfl⟩, f.1 y rfl, fun i u v => by simpa only [KeccakPrograms.lo_e] using congrArg KeccakPrograms.lo ((f.2.2 i u v).trans (z i v ((Nat.add_lt_add_left v 4).trans_le f.2.1)))⟩
omit h in
theorem _root_.TowerProofs.SliceQuantum.Lf.KnowU.wide {l : Lf} {h : l.Ok} {D} (k : Lf.KnowU h D) : Lf.KnowBlock h D := fun y ln r => k y ln ⟨r.1, fun c u _ => r.2 c u⟩
/-- two lanes with different cids, any places of the tops; the errors do not add -/
theorem stepKU (n : t.nL = 2) (ne : (t.lf 0).cid ≠ (t.lf 1).cid) (l : ∀ j < 2, x ≤ 4 + (t.lf j).nl.mx) {D0 : t.LgK} {ω0} (g : ω0 ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0) (o : ∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) :
    (FamilyFormats.ideal t.κ2 t.hK).Rare (fun D => ¬ ∀ j u, Lf.KnowU (h.2 j u).1 D) D0 Q (ρ ^ 2 * (Q * (1 / 2 ^ (128 + x)) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256)) := Ideal.rare _ (fun _ => id) fun A hQ => by
  have k := fun ω0 g => FamilyFormats.knowTight (π := (t.lf 0).κ) (C := {(t.lf 1).cid}) (h := (t.lf 1).hd) (N := (t.lf 0).N) (N' := (t.lf 1).N) Lf.hK (fun _ _ => ne) rfl (fun _ => (Lf.safeY (h.2 0 (by omega)).1 (l 0 two_pos)).2)
    (fun _ => (Lf.safeY (h.2 1 (by omega)).1 (l 1 one_lt_two)).2) (epsX (by have := l 0 two_pos; have := GeneratorTree.mx8 (s := (t.lf 0).nl); omega)) (D0 := D0) (ω0 := ω0) g o q0 A
  rw [show FamilyFormats.ideal (t.lf 0).κ Lf.hK = FamilyFormats.ideal t.κ2 t.hK from rfl] at k
  exact (Ideal.PrC_mono _ fun _ _ => mt fun x => fun | 0, _ => Lf.knowU _ x.1 | 1, _ => Lf.knowU _ x.2 | _ + 2, u => by omega).trans (k _ g hQ)
theorem stepKX (n : t.nL = 2) (ne : (t.lf 0).cid ≠ (t.lf 1).cid) (l : ∀ j < 2, x ≤ 4 + (t.lf j).nl.mx) {D0 : t.LgK} {ω0} (g : ω0 ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0) (o : ∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) :
    (FamilyFormats.ideal t.κ2 t.hK).Rare (fun D => ¬ ∀ j u, Lf.KnowBlock (h.2 j u).1 D) D0 Q (ρ ^ 2 * (Q * (1 / 2 ^ (128 + x)) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256)) := fun β A a => by
  refine (Ideal.PrC_mono _ fun ω m => ?_).trans (stepKU h n ne l g o q0 β A a); clear a g o q0 m
  induction A generalizing D0 with | ret => exact mt fun k j u => (k j u).wide | ask _ _ ih => exact .imp (mt fun k j u => (k j u).wide) (ih _)
theorem know_block {D : t.LgK} (k : ∀ j u, Lf.KnowBlock (h.2 j u).1 D) : KnowK h D := knowL h fun j u y l r => (k j u y l r).imp fun _ z => ⟨z.1, z.2.1⟩
end TL
#print axioms Fam.stepGX
#print axioms TL.stepHX
#print axioms TL.stepKU
end TowerProofs.SliceQuantum
