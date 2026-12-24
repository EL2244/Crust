import TowerBytes.StepHSliceWorld
/-! Step H on the NARROW slice: only calls with the flags, the constant 0x7170 and the rank of the batch go to the oracle; all others are real BLAKE3. -/
set_option maxRecDepth 20000
namespace TowerProofs.BlakeCipher
open Rows TowerField SlotProgramsModel Classical
variable {π : Par} {w : K → Prop} (hw : ∀ t t', w t → π.sqc t = some t' → w t') {n0 : ℕ}
/-- the sorts, cut down to the counters with w -/
@[reducible] noncomputable def nar : Par := { π with
  gs t := if w t then π.gs t else .junk
  sqc t := if w t then π.sqc t else none
  sqc_ok t t' e := have e := Option.ite_none_right_eq_some.1 e; have o := π.sqc_ok _ _ e.2; ⟨(if_pos e.1).trans o.1, (if_pos (hw _ _ e.1 e.2)).trans o.2.1, o.2.2⟩ }
@[reducible] def NF.nar (N : NF π n0) : NF (nar hw) n0 := ⟨N.X, N.fd, N.fd_inj, N.fd_mem, N.ro, N.tbl, N.kx, N.kx_inj, N.tk, N.tg⟩
variable {hw} {N : NF π n0}
theorem srt_of {t : D} (c : w t.c) : srt (nar hw) t = srt π t := if_congr Iff.rfl (if_pos c) rfl
theorem srt_nar {t s} (a : srt (nar hw) t = s) (g : s.g = true) : srt π t = s ∧ IsG t ∧ w t.c :=
  have i := isG (a ▸ g); have c := by_contra fun c => by cases a.symm.trans ((if_pos i).trans (if_neg c)); cases g
  ⟨(srt_of c).symm.trans a, i, c⟩
theorem Ex.nar {α} {B C : In × Out → Prop} (k : ∀ z y, IsG z.ct ∧ w z.ct.c → B (z, y) → C (z, y)) {f p st pe rd off rts} {a : α} (h : Ex B (N.nar hw) f p st pe rd off rts a) : Ex C N f p st pe rd off rts a := by
  have ch : ∀ {o s d}, Ch (BlakeCipher.nar hw) B o s d → Ch π C o s d := fun c => by
    induction c with
    | col0 a m => exact have g := srt_nar a rfl; .col0 g.1 (k _ _ g.2 m)
    | col _ a m i => exact have g := srt_nar a rfl; .col i g.1 (k _ _ g.2 m)
    | digBase a b m => exact have g := srt_nar a rfl; .digBase g.1 b (k _ _ g.2 m)
    | dig _ a m i => exact have g := srt_nar a rfl; .dig i g.1 (k _ _ g.2 m)
  have fl : ∀ {t s l z}, Fl (BlakeCipher.nar hw) B t s l z → Fl π C t s l z ∧ IsG z.ct ∧ w z.ct.c := fun c => by
    induction c with
    | last a b t => exact have g := srt_nar a rfl; ⟨.last g.1 (fun e => b ((if_pos g.2.2).trans e)) t, g.2⟩
    | more a b m _ i => exact have g := srt_nar a rfl; ⟨.more g.1 (fun e => b fun u => e ((if_pos g.2.2).symm.trans u)) (k _ _ g.2 m) i.1, i.2⟩
  induction h with
  | ret => exact .ret
  | send m l _ i => exact .send m l i
  | commit r o l _ i => exact .commit r o l i
  | coin a e m _ i =>
    obtain ⟨a, g⟩ := fl a
    refine .coin a e (k _ _ g m) fun c x => i c ⟨x.1, fun j t y u v => ?_⟩
    replace u := (if_pos g.2).symm.trans u; have o := (π.sqc_ok _ _ u).2.2
    exact x.2 j t y u (k _ _ ⟨⟨⟨g.1.1.1, g.1.1.2.1, o.2, g.1.1.2.2.2⟩, o.1, g.1.2.2⟩, hw _ _ g.2 u⟩ v)
  | @read l _ _ _ _ _ _ _ _ _ _ e o _ i =>
    refine .read e ?_ i; clear e; change Opn _ _ (N.tb f l) _ _ _ at o
    generalize N.tb f l = x at o; obtain ⟨d | _, _⟩ := x; swap; exact o.imp fun _ y => ⟨ch y.1, y.2⟩
    unfold Opn at o ⊢; dsimp only at o ⊢; generalize d + 1 = d at o ⊢
    induction o with
    | col c e t => exact .col (ch c) e t
    | node _ a t m i => exact have g := srt_nar a rfl; .node i g.1 t (k _ _ g.2 m)
attribute [local irreducible] srt ctr okH Tag.tagK ivD d2 in
theorem regd_nar {VT c} (R : Regd N VT c) (h : ∀ k < 256, ∀ s < 256, w (ctr c.rank k s)) : Regd (N.nar hw) VT c := by
  have b := fun k u (b : Bool) => h k u b.toNat (b.toNat_lt.trans (by omega)); have z := fun k u => h k u 0 (by omega)
  have s : ∀ {t}, w t → srt (nar hw) (ctD t) = srt π (ctD t) ∧ (nar hw).sqc t = π.sqc t := fun {t} e => ⟨srt_of (t := ctD t) e, if_pos e⟩
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := R
  refine ⟨⟨fun x => ?_, fun x => ?_, fun x u => (s (h 4 (by omega) x u)).1.trans (r.c x u), (s (z 5 (by omega))).1.trans r.n, (s (z 6 (by omega))).1.trans r.d⟩, r1, r2, r3, r4, fun d m => ?_⟩
  · rw [(s (b 1 (by omega) x)).1, (s (b 1 (by omega) x)).2]; exact r.a x
  · rw [(s (b 2 (by omega) x)).1, (s (b 2 (by omega) x)).2]; exact r.b x
  · obtain ⟨f, k, x1, x2, x3, x4, x5⟩ := r5 d m
    exact ⟨f, k, x1, x2, x3, ⟨x4.1, fun z u => x4.2 z fun e => u (ite_eq_right_iff.2 fun _ => e)⟩, x5⟩
end TowerProofs.BlakeCipher
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum Bt Nt TLanes TL GSeal.ImagePinning Im
open Rows (In Out)
/-- IV words, length 64, flags 0x1b, counter = kind + 256 sub + 2^16 + 0x7170 2^32 -/
def Nar (z : In) : Prop := IsG z.ct ∧ z.ct.c.toNat / 65536 = 0x71700001
open Classical in
def mixN (B : In × Out → Prop) (g : In × Out) : Prop := if Nar g.1 then B g else RealB g
theorem acc_nar {n fd h} {N : NF (ModelParams.par (n := n) fd h) 1024} {VT c ϖ S B C} (R : Regd N VT c) (r : c.rank = 1) (k : ∀ π (N : NF π 1024), Regd N VT c → SlotProgramsModel.Acc B ϖ N c [] S) (m : ∀ z y, Nar z → B (z, y) → C (z, y)) : SlotProgramsModel.Acc C ϖ N c [] S := by
  have hw : ∀ t t' : TowerField.K, t.toNat / 65536 = 0x71700001 → (ModelParams.par fd h).sqc t = some t' → t'.toNat / 65536 = 0x71700001 := fun t t' c e => by
    rw [← Option.some.inj (Option.ite_none_right_eq_some.1 e).2, BitVec.toNat_ofNat]; omega
  obtain ⟨_, _, _, a1, a2, a3⟩ := k _ _ (regd_nar (hw := hw) R fun k u s v => by rw [r, ModelParams.ctr_nat (by omega) u v]; omega)
  exact ⟨_, _, _, a1, a2, Ex.nar (hw := hw) (N := N) m a3⟩
theorem node_nar {σ} (t : Bt) {R VT μ inv ix tv} {A : Tb → Adv σ × σ} {c d S b x B} (g : Regd t.NN VT c) (k : c.rank = 1) (e : c.fds = [d]) (o : okN R VT μ inv ix A c.ns (last c d) = true) (l : S.length = c.ns)
    (r : (sl (nodeCheck R tv S b)).Runs (mixN B) true) : SlotProgramsModel.Acc B ⟨VT, tv, x⟩ t.NN c [] S :=
  acc_nar (fd := t.fd) (h := t.inj) g k (fun _ _ g => node_acc g e o l ((sl_iff _).1 r)) fun z y u m => by have := (if_pos (show z.ct.d = LF from u.1.2.2)).mp m; rwa [mixN, if_pos u] at this
/-- both worlds: the cipher asked both ways, or a random function; set-up calls D0 given -/
def RareH {t : TL} (h : t.Ok) (R : t.toBt.Lg → Prop) : Prop := ∀ D0 (Q : ℕ), (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) → ¬ (sig t.π).Col (· ∈ D0) → D0.card + Q ≤ 2 ^ 130 →
  (ideal t.π (TL.hJ h)).Rare (¬ R ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256)) ∧ (idealG t.π).Rare (¬ R ·) D0 Q (1 ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))
theorem rareH {t : TL} (h : t.Ok) {R} (i : ∀ D, t.KnowH D → R D) : RareH h R := fun _ _ x y z => ⟨Ideal.rare _ (fun D => mt (i D)) (stepH0 h x y z), Ideal.rare _ (fun D => mt (i D)) (stepHF h x y z)⟩
/-- DownC with the log asked on the narrow slice only -/
def Im.DownN (I : Im) (t : TLanes) (D : t.toBt.Lg) : Prop := ∀ V : List (List Leaf.Dg × ByteArray), ∃ L : TLanes.Lv, L.length ≤ V.length * I.nb ∧
  (∀ y ∈ L, ∃ v ∈ V, ∃ f J, t.Dec D 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧ ∀ y, I.EvC (mixN (prim t.π (· ∈ D))) V y → t.EvBase RealK L y
variable {σ τ ρ : Type} {I : Im} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin}
/-- a batch that passes under real BLAKE3 passes on any log that holds its narrow calls -/
theorem real_nar {B V y} (c : ∀ v ∈ V, ∀ g ∈ (I.cli v.1 v.2).calls Rows.E, Nar g.1 → B g) : I.EvC RealB V y → I.EvC (mixN B) V y := fun ⟨v, m, r, q⟩ =>
  ⟨v, m, run_of r ▸ OP.runs_of_calls _ _ fun g u => by
    unfold mixN; split; exact c v m g u ‹_›
    generalize I.cli v.1 v.2 = p at u
    induction p with
    | ret => cases u
    | ask _ _ i => exact (List.mem_cons.1 u).elim (fun e => e ▸ rfl) (i _), q⟩
variable (o : I.okDisj a f aL row pin = true)
include o
attribute [local irreducible] opOk okBack sym heads Im.lf FOneLane.Im.fdBatch Im.em Im.h mixN in
theorem cli_nar {L q B} (r : (I.cli L q).Runs (mixN B) true) : (I.tLanes a f).Pass B 0 (wds L) := by
  obtain ⟨o, k⟩ := okDisj_ok o; obtain ⟨u, r⟩ := gd_ok r; have b : (I.t0 a f).bat 0 = true := decide_eq_true u.1
  have c := fun {x} (e : (decide (I.nf ≤ I.ns) || x) = true) => (Bool.or_eq_true_iff.1 e).resolve_left (by simpa using u.1)
  have h := (Im.ok_all o).2.2.1
  have := node_nar (I.tLanes a f).toBt (x := 0) (TL.regd h b) rfl rfl (c (k _ (.head _))) ((wds_len L).trans u.2) r
  exact ⟨b, _, 0, fun _ _ _ _ => rfl, this⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h in
theorem downN {D} (k : (I.tLanes a f).KnowH D) : I.DownN (I.tLanes a f) D := fun V => by
  refine (TShort.pool (A := fun v => v ∈ V ∧ (I.cli v.1 v.2).Runs (mixN (prim (I.tLanes a f).π (· ∈ D))) true) (R := fun v l => ∀ J < v.1.length, (I.tLanes a f).EvBase RealK l (J % 2, item (wds v.1) J)) (fun _ => I.nb) (fun v r => ?_) V).imp fun L x => ⟨by simpa using x.1, x.2.1, ?_⟩
  · obtain ⟨-, l, n⟩ := (both o).1 _ _ _ r.2; obtain ⟨g, d, w⟩ := k.2 _ _ (cli_nar o r.2)
    refine ⟨(List.range _).map fun J => ((J % 2, item (wds v.1) J), _), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, g, J, d, rfl⟩, fun _ i J m => ?_⟩
    have := w J (show _ < I.nb by omega); rw [n] at this
    exact ⟨this.1, _, i (List.mem_map_of_mem (List.mem_range.2 (by omega))), this.2⟩
  · rintro ⟨_, y⟩ ⟨v, m, r, J, e, rfl⟩
    exact (show _ = y from item_get e) ▸ x.2.2 _ (List.Subset.refl _) v m ⟨m, r⟩ J (List.getElem?_eq_some_iff.1 e).1
attribute [local irreducible] Im.gs Im.tLanes Im.okDisj RareH in
/-- any image and advice that pass the test -/
theorem FinN (h : (I.tLanes a f).Ok) : RareH h (I.DownN (I.tLanes a f)) := rareH h fun _ => downN o
#print axioms FinN
#print axioms real_nar
end TowerProofs.ByteImages.FTwoLanes
