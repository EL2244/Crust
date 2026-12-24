import TowerProofs.TowerNodeRank
import TowerProofs.SealTopOracle
/-! The short tower: leaf, batch, and under G a seal or a plain top (m over batches). Three games, three plain oracle steps. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
open Classical
namespace TowerProofs.SliceQuantum
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0 clK)
/-- a format under G: image digest and number, seal or top, numbers with certificates, the batch below a top, lanes absorbed in the statement's place -/
structure GF (n : ℕ) where
  fd : Rows.D
  id : ℕ
  top : Bool
  vk : Vk
  lv : (LvC ⊕ UdC) × List LvC
  ch : Fin n
  skip : ℕ
structure TShort extends Nt where
  m : ℕ
  gf : Fin m → GF (n + 1)
  ginj : ∀ i j, (gf i).fd = (gf j).fd → (gf i).id % 2 ^ 32 = (gf j).id % 2 ^ 32 → i = j
  /-- fillers of unused slots: any function of the list -/
  pad : Fin m → List Dg → ℕ → Dg
def wds (l : List Dg) : List Q := l.flatMap fun y => [SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d]
theorem toQ_fl' (S) : toQ (fl S) = S := by have := toQ_fl S []; rw [List.append_nil] at this; exact this.trans (List.append_nil _)
/-- the digest of the verifier's statement under real BLAKE3 -/
def digR (r : ℕ) (S : List Q) : Dg := cvD ((digP (ctr r 6 0) (((fl S).length + 7) / 8) (ivD S.length) (fl S)).run Rows.E)
theorem dgs_wds {f : ℕ → Dg} {n J} (h : J < n) : dgs (wds ((List.range n).map f)) J = wds [f J] := by
  have : ∀ (l : List Dg) J y, l[J]? = some y → dgs (wds l) J = wds [y] := fun l => by
    induction l with
    | nil => exact fun _ _ e => by cases e
    | cons a l ih => exact fun J y e => match J, e with | 0, e => by cases e; rfl | J + 1, e => ih J y e
  exact this _ _ _ (by simp [h])
theorem item_wds {f : ℕ → Dg} {n J} (h : J < n) : item (wds ((List.range n).map f)) J = f J := by
  have := dgs_wds (f := f) h; simp only [dgs, wds, List.flatMap_singleton, List.cons.injEq, and_true] at this
  rw [item, wds, this.1, this.2]; simp only [dg, cvD, d2, lo_q2, hi_q2]
theorem wds_len (l) : (wds l).length = 2 * l.length := by induction l <;> simp_all [wds]; omega
theorem words_fl {f : ReferenceVerifier.Fmt} {S} (h : S.length = f.ns) : words dK0 f (fl S) = S := by
  exact List.ext_getElem (by simp [words, R, h]) fun i _ t => by simp [words, R, dK0, toQ_fl', t]
namespace TShort
variable (t : TShort) (i : Fin t.m)
abbrev F : ReferenceVerifier.Fmt := (t.gf i).vk.f
abbrev PT : Prog := t.T (t.F i).tab
abbrev q0 : ReferenceVerifier.Lv := (t.F i).lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
/-- slots of the batch below; slots in all -/
def bs : ℕ := t.ns (t.gf i).ch / 2
def capSlot : ℕ := if (t.gf i).top then 2 ^ (t.F i).gg * t.bs i else 2 ^ ((t.F i).gg + 3)
def slot (L : List Dg) (J : ℕ) : Dg := L.getD J (t.pad i L J)
def run (L : List Dg) (k : ℕ) : List Q := wds ((List.range (t.bs i)).map fun J => t.slot i L (t.bs i * k + J))
/-- the statement that the verifier computes: the slots, or the digests of the runs -/
def S (L : List Dg) : List Q := if (t.gf i).top then wds ((List.range (2 ^ (t.F i).gg)).map fun k => digR (t.rk (t.gf i).ch) (t.run i L k)) else wds ((List.range (2 ^ ((t.F i).gg + 3))).map (t.slot i L))
structure St where
  i : Fin t.m
  ep : Rows.D
  L : List Dg
  len : L.length < 2 ^ 32
@[reducible] def NShort : GSeal.FStmt where
  X := t.St
  sid x d := ⟨(t.gf x.i).fd, ⟨0, x.ep.d, 0, 0⟩, d, ⟨.ofNat 64 (x.L.length + 2 ^ 32 * ((t.gf x.i).id % 2 ^ 32)), x.ep.a, x.ep.b, x.ep.c⟩⟩
  lh x := lg ((x.L.length + 2) / 3)
  lst x := flat x.L ++ List.replicate (12 * ((x.L.length + 2) / 3) - 4 * x.L.length) 0
  stm x := fl (t.S x.i x.L)
  skip x := (t.gf x.i).skip
  dp x l := let q := (t.F x.i).lv.getD l ⟨0, 0, 0, 0, 0, 0, 0⟩; q.lk + lg q.nco
  nw x l := if l = 0 then 64 else 2 * 2 ^ ((t.F x.i).lv.getD l ⟨0, 0, 0, 0, 0, 0, 0⟩).fb
  sid0 _ _ := ⟨rfl, rfl⟩
  inj := by
    rintro ⟨i, ⟨_, _, _, _⟩, L, a⟩ ⟨j, ⟨_, _, _, _⟩, L', b⟩ _ h
    simp only [Rows.In.mk.injEq, Rows.D.mk.injEq, and_true, true_and] at h
    obtain ⟨h1, rfl, h2, rfl, rfl, rfl⟩ := h
    replace h2 := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at h2
    cases t.ginj i j h1 (by omega)
    have l : L.length = L'.length := by omega
    exact ⟨by simp only [l], by simp only [List.length_append, flat_len, l], fun u => by simp only [l] at u; cases flat_inj (List.append_cancel_right u); rfl⟩
def ref : List ReferenceVerifier.Ins := if (t.gf i).top then (t.F i).ref else (t.gf i).vk.ref
/-- The check under G: the list fits, and the verifier's instructions pass on calls in B -/
def PassShort (B : Rows.In × Rows.Out → Prop) (x : t.St) : Prop := x.L.length ≤ t.capSlot x.i ∧ ∃ ρ, ∀ (p : IOP _ _ _ O) a, (cx0 1024 t.tv ρ (t.NShort.stm x)).Run p (t.ref x.i) a → GSeal.Top B t.NShort x p a
/-- The batch check of the middle game: the top's rows hold on W, its calls and the digest of S are in B -/
def RowB (B : Rows.In × Rows.Out → Prop) (W : Rows.Client) (S : List Q) : Prop := (t.gf i).top ∧ ∃ pub, (t.PT i).Sat (wd W pub) ∧ (t.PT i).Tru t.tv (wd W pub) ∧
  (∀ c e, (t.PT i).ct[ctq (t.PT i).inb c]? = some e → B (Rows.gate (W.cal c) e)) ∧ Dig B (t.rk (t.gf i).ch) S [pub 1, pub 2]
noncomputable def TBShort : TowerProofs.T2 Q := epsilon fun TB => Tabs (t.F i) (t.PT i) TB t.tv
structure OkT : Prop where
  good : ∀ TB, ReferenceVerifier.Good (t.F i) (t.PT i) TB (t.q0 i) (t.F i).lv.tail (t.gf i).lv.1 (t.gf i).lv.2
  num : 11 ≤ (t.F i).tab ∧ (t.F i).nm = 0 ∧ (t.F i).np = 2 ∧ (t.F i).ns = 2 * 2 ^ (t.F i).gg ∧ t.bat (t.gf i).ch
  txt : (t.PT i).view = t.VT ∧ ∃ (σ : Type) (A : Adv σ) (s : σ), check (t.PT i) A s ((Top.m (t.kid (t.gf i).ch)).pg t.bv) = true
def OkS : Prop := (t.gf i).vk.GoodK (t.q0 i) (t.F i).lv.tail (t.gf i).lv.1 (t.gf i).lv.2 ∧ (t.gf i).vk.P = t.KP ∧ t.KP.ncall ≤ 64 * (t.F i).neu
def Ok : Prop := t.toBt.Ok ∧ bitOk t.VT t.bv = true ∧ ∀ i, 4 ≤ (t.F i).X ∧ if (t.gf i).top then t.OkT i else t.OkS i
noncomputable def pShort : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) O := if (t.gf i).top then VQ (coin0 1024) dK0 (t.F i) (t.PT i) (t.TBShort i) (t.q0 i) (t.F i).lv.tail (t.gf i).lv.1 (t.gf i).lv.2
  else (t.gf i).vk.VK (coin0 1024) dK0 (t.q0 i) (t.F i).lv.tail (t.gf i).lv.1 (t.gf i).lv.2
/-- the extractors: unique decoding of the committed table, level by level -/
noncomputable def lnExtract (T : List (Tab (List TowerField.K))) (o : O) (J : ℕ) : ℕ → TowerField.K := (clK 1024 (t.gf i).vk (t.q0 i) (t.F i).lv.tail (t.gf i).lv.1 (t.gf i).lv.2 (fun _ => ()) T o J).ln
noncomputable def clShort (T : List (Tab (List TowerField.K))) (o : O) (al : ℕ) : Rows.Client :=
  (kl (t.F i)).cl (((coin0 1024).core (t.F i).X dK0 ((kl (t.F i)).sys (t.PT i)) ((t.F i).LN + 10) (lv0 (coin0 1024) dK0 (t.F i) (t.q0 i) (t.gf i).lv.1) (lvs (coin0 1024) dK0 (t.F i) 1 (t.F i).lv.tail (t.gf i).lv.2)).X T o) al
/-- every slot has a leaf that passes on true Keccak calls; every run has a batch that passes on true BLAKE3 calls -/
def Fit (L : List Dg) (f : ℕ → ℕ → TowerField.K) (W : ℕ → Rows.Client) : Prop :=
  if (t.gf i).top then ∀ k < 2 ^ (t.F i).gg, t.RowB i RealB (W k) (t.run i L k) else ∀ J < 2 ^ ((t.F i).gg + 3), t.Row RealK (t.slot i L J) (f J)
def ΦShort (x : t.St) (T : List (Tab (List TowerField.K))) (o : O) : Prop := o.1 = t.NShort.stm x → t.Fit x.i x.L (t.lnExtract x.i T o) (t.clShort x.i T o)
abbrev LgShort := Finset (Rows.In × GSeal.Cell)
def DecShort (D : LgShort) (x : t.St) (f : ℕ → ℕ → TowerField.K) (W : ℕ → Rows.Client) : Prop := ∃ tr o, t.NShort.fmt.Acc (· ∈ D) x (t.NShort.ver (t.pShort ·.i) x) [] tr o ∧
  let T := t.NShort.ins x (t.NShort.fmt.tabs (· ∈ D) x tr); f = t.lnExtract x.i T o ∧ W = t.clShort x.i T o
def KnowShort (D : LgShort) : Prop := ∀ x, t.PassShort (GSeal.prim (· ∈ D)) x → ∃ f W, t.DecShort D x f W ∧ t.Fit x.i x.L f W
variable {t i}
theorem tabsShort (o : t.OkT i) : Tabs (t.F i) (t.PT i) (t.TBShort i) t.tv :=
  epsilon_spec (tabs_ex t.tab (fun i => by unfold Nt.tab; split; exacts [ProgramTables.tabN_ml ‹_›, ProgramTables.tabP_ml _ _]) (fun i l => funext fun _ => if_pos l) (funext fun _ => if_neg (by have := o.num.1; omega)))
variable (h : t.Ok)
include h
theorem bs_ok (b : t.bat (t.gf i).ch) : 2 * t.bs i = t.ns (t.gf i).ch ∧ 0 < t.bs i ∧ 2 * t.bs i ≤ 65536 ∧ t.rk (t.gf i).ch < 65536 := by
  have o := h.1.2.2 _ b; have e := o.good.num.2.2.2.2.1; have := o.num; have := Nat.two_pow_pos ((t.vk (t.gf i).ch).f.gg + 3); rw [show _ + 4 = _ + 3 + 1 from rfl, pow_succ] at e; unfold bs Bt.ns at *; omega
theorem safeShort (x : t.St) : (t.pShort x.i).Safe (1 / 2 ^ 132) (t.ΦShort x) [] := by
  obtain ⟨e, o⟩ := h.2.2 x.i
  replace e : (1 / 2 ^ (128 + (t.F x.i).X) : ℝ) ≤ 1 / 2 ^ 132 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold pShort ΦShort Fit; split_ifs at o ⊢ with b
  · refine IOP.Safe.mono e (fun T a _ y s k m => ?_) (safeQ dK0 (o.good _) (by show 4096 ≤ 1 + 4 * 1024; omega) (tabsShort o))
    obtain ⟨r1, r2, r3⟩ := y.2 k m; obtain ⟨-, n1, n2, n3, n4⟩ := o.num; have u := bs_ok h n4
    refine ⟨b, _, r2, r3, fun c d e => Rows.n4_sound _ _ (r1 c d e), ?_⟩
    have : [pubV (t.F x.i) (words dK0 (t.F x.i) a.1) k 1, pubV (t.F x.i) (words dK0 (t.F x.i) a.1) k 2] = dgs (words dK0 (t.F x.i) a.1) k := by simp [pubV, n1, n2, dgs, Nat.mul_comm]
    have l : (t.run x.i x.L k).length = 2 * t.bs x.i := by simp [run, wds_len]
    rw [this, s, words_fl (by simp [S, b, wds_len, n3]), S, if_pos b, dgs_wds m]
    refine ⟨rfl, ?_, by omega, by omega, u.2.2.2⟩
    simp only [wds, List.flatMap_singleton, dq, d2, List.getD_cons_zero, List.getD_cons_succ, lo_q2, hi_q2]
    refine OP.runs_of_calls _ _ ?_
    generalize digP _ _ _ _ = p
    induction p with
    | ret => nofun
    | ask _ _ ih => exact List.forall_mem_cons.2 ⟨rfl, ih _⟩
  · refine IOP.Safe.mono e (fun T a _ y s J m => ?_) (Rgs.clK_ok o.1 le_rfl fun _ => ())
    obtain ⟨⟨s1, s2⟩, u⟩ := y J m
    rw [o.2.1] at s1 s2
    refine ⟨⟨_, fun i z k => (s1 i z k).trans ?_, s2⟩, fun c k => u c (k.trans_le o.2.2)⟩
    cases z with
    | pub j =>
      have w : ∀ i, dK0 a.1 i = (t.S x.i x.L).getD i 0 := fun i => by rw [s, dK0, toQ_fl']
      rw [← item_wds (f := t.slot x.i x.L) m, ← show t.S x.i x.L = _ from if_neg b, item, ← w, ← w]
      match j, h.1.1.pub i j k with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ => rfl
theorem knowStep {D} (k : t.NShort.Know (t.pShort ·.i) t.ΦShort D) : t.KnowShort D := fun x ⟨_, ρ, a⟩ => by
  obtain ⟨o, r⟩ : ∃ o, (cx0 1024 t.tv ρ (t.NShort.stm x)).Run (t.pShort x.i) (t.ref x.i) (t.NShort.stm x, o) := by
    have o := (h.2.2 x.i).2; unfold pShort ref; split_ifs at o ⊢
    exacts [runQ _ (o.good _) (tabsShort o), Vk.runK (C := cx0 1024 _ _ _) o.1]
  obtain ⟨tr, c, f⟩ := k x _ (a _ _ r); exact ⟨_, _, ⟨tr, _, c, rfl, rfl⟩, f rfl⟩
theorem stepG {β : Type} {Q : ℕ} (A : OP Rows.In (Rows.In × GSeal.Cell) β) (hQ : ∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) :
    GSeal.ideal.Pr (fun ω => ¬ t.KnowShort (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 := (Ideal.Pr_mono _ fun _ => mt (knowStep h)).trans (GSeal.knowStep (safeShort h) (by positivity) A hQ)
omit h
variable (t) in
def InjDigest (D : t.Lg) : Prop := ∀ r S S' d, Dig (prim t.π (· ∈ D)) r S d → Dig (prim t.π (· ∈ D)) r S' d → S = S'
variable (t) in
def KnowB (D : t.Lg) : Prop := (t.Know D ∧ t.InjDigest D) ∧ ∀ i W S, t.RowB i (prim t.π (· ∈ D)) W S → ∃ f, t.Dec D (t.gf i).ch f ∧ ∀ J < t.bs i, t.Row RealK (item S J) (f J)
theorem injDigest_of {D : t.Lg} (hc : ¬ (sig t.π).Col (· ∈ D)) (nh : ∀ e ∈ D, ¬ Hit t.π e) : t.InjDigest D := fun r S S' d a b => by
  have k : ∀ {S}, Dig (prim t.π (· ∈ D)) r S d → (hp t.fd t.inj fun _ => ⟨0, 0, 0, 0⟩).dom (nm r, fl S) ∧ ((hp t.fd t.inj fun _ => ⟨0, 0, 0, 0⟩).prog (nm r, fl S)).Runs (prim t.π (· ∈ D)) (dq d) := fun {S} q => by
    have l := fl_len S; have := q.2.2
    simp only [HP.dom, HP.prog, dn_nm q.2.2.2.2, show (fl S).length / 2 = S.length by omega]
    exact ⟨by omega, q.2.1⟩
  simpa only [toQ_fl'] using congrArg toQ (HP.inj _ hc nh (k a).1 (k b).1 rfl (k a).2 (k b).2)
include h
theorem knowB {D} (k : t.Know D) (j : t.InjDigest D) : t.KnowB D := ⟨⟨k, j⟩, fun i W S ⟨b, pub, r2, r3, g, d⟩ => by
  have o := (h.2.2 i).2; rw [if_pos b] at o; obtain ⟨v, _, _, _, c⟩ := o.txt; have n := o.num.2.2.2.2
  obtain ⟨par, S', l, a, d'⟩ := client_sem (N := t.NN) c (v ▸ h.2.1) (v ▸ Bt.regd h.1 n) _ _ r2 r3 g
  obtain rfl : par = [] := have ⟨_, _, _, s, _⟩ := a; s.elim (·.2) fun n => absurd rfl n.1
  cases j _ _ _ _ d d'
  exact (k _ _ ⟨n, _, _, zx, v ▸ a⟩).imp fun _ x => ⟨x.1, fun J m => x.2 J (by have := bs_ok h n; omega)⟩⟩
/-- BLAKE3's cipher ideal, both directions -/
theorem stepH {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : OP (Rows.In ⊕ (Rows.D × Rows.D) × Rows.Out) (Rows.In × BlakeCipher.Cell t.π) β) (hQ : ∀ ω, (A.calls ((ideal t.π (hJ h.1)).ans ω)).length ≤ Q) :
    (ideal t.π (hJ h.1)).Pr (fun ω => ¬ t.KnowB ((ideal t.π (hJ h.1)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q :=
  (Ideal.Pr_mono _ fun ω c => by_contra fun n => have g := Ideal.log_gr _ ω A ∅ fun _ m => (Finset.notMem_empty _ m).elim
    c (knowB h (Bt.know h.1 g (NF.knowF (Bt.safe h.1) (law _ _ g) n)) (injDigest_of (fun c => n (.inl c)) fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩)))).trans (NF.rfC (Bt.tagged h.1) (by norm_num) (c0 h.1) q0 _ A hQ)
omit h
/-! The three games differ in the evidence for an item only. -/
variable (t)
abbrev Lv0 := List (Dg × (ℕ → TowerField.K))
def EvBase (K : KeccakPerm.S × KeccakPerm.S → Prop) (L : Lv0) (y : Dg) : Prop := ∃ ln, (y, ln) ∈ L ∧ t.Row K y ln
def EvClient (B : Rows.In × Rows.Out → Prop) (L : Lv0) (V : List (Fin t.m × Rows.Client × List Q)) (y : Dg) : Prop := t.EvBase RealK L y ∨ ∃ v ∈ V, t.RowB v.1 B v.2.1 v.2.2 ∧ ∃ J < t.bs v.1, y = item v.2.2 J
def EvPass (G : Rows.In × Rows.Out → Prop) (L : Lv0) (U : List t.St) (y : Dg) : Prop := t.EvBase RealK L y ∨ ∃ x ∈ U, t.PassShort G x ∧ y ∈ x.L
variable {t}
theorem pool {α β : Type} {A : α → Prop} {P : β → Prop} {R : α → List β → Prop} (n : α → ℕ) (k : ∀ u, A u → ∃ l : List β, l.length ≤ n u ∧ (∀ b ∈ l, P b) ∧ ∀ l', l ⊆ l' → R u l') :
    ∀ U : List α, ∃ l : List β, l.length ≤ (U.map n).sum ∧ (∀ b ∈ l, P b) ∧ ∀ l', l ⊆ l' → ∀ u ∈ U, A u → R u l'
  | [] => ⟨[], le_rfl, nofun, nofun⟩
  | u :: U => by
    obtain ⟨W, a, b, e⟩ := pool n k U
    by_cases r : A u
    · obtain ⟨l, x, y, z⟩ := k u r
      exact ⟨l ++ W, by simp; omega, List.forall_mem_append.2 ⟨y, b⟩, fun l' s => List.forall_mem_cons.2 ⟨fun _ => z l' fun _ m => s (List.mem_append_left _ m), e l' fun _ m => s (List.mem_append_right _ m)⟩⟩
    · exact ⟨W, a.trans (by simp), b, fun l' s => List.forall_mem_cons.2 ⟨fun z => (r z).elim, e l' s⟩⟩
/-- tower => batches in clear: one decoded leaf a slot of a seal, one decoded client a run of a top -/
theorem red2 {D} (k : t.KnowShort D) (L U) : ∃ L' V, (L'.length ≤ (U.map fun x => 2 ^ ((t.F x.i).gg + 3)).sum ∧ ∀ y ∈ L', ∃ x ∈ U, ∃ f W J, t.DecShort D x f W ∧ y = (t.slot x.i x.L J, f J)) ∧
    (V.length ≤ (U.map fun x => 2 ^ (t.F x.i).gg).sum ∧ ∀ v ∈ V, ∃ x ∈ U, ∃ f W J, t.DecShort D x f W ∧ v = (x.i, W J, t.run x.i x.L J)) ∧ ∀ y, t.EvPass (GSeal.prim (· ∈ D)) L U y → t.EvClient RealB (L ++ L') V y := by
  have sl : ∀ (x : t.St), ∀ y ∈ x.L, ∃ J < x.L.length, t.slot x.i x.L J = y := fun x y m => have ⟨J, l, e⟩ := List.getElem_of_mem m; ⟨J, l, by simp [slot, l, e]⟩
  obtain ⟨L', a1, a2, a3⟩ := pool (A := fun x => x ∈ U ∧ t.PassShort (GSeal.prim (· ∈ D)) x ∧ ¬ (t.gf x.i).top) (P := fun y : Dg × _ => ∃ x ∈ U, ∃ f W J, t.DecShort D x f W ∧ y = (t.slot x.i x.L J, f J)) (R := fun x l => ∀ y ∈ x.L, t.EvBase RealK l y)
    (fun x => 2 ^ ((t.F x.i).gg + 3)) (fun x ⟨q, p, b⟩ => by
      obtain ⟨f, W, d, g⟩ := k x p; have c := p.1; rw [Fit, if_neg b] at g; rw [capSlot, if_neg b] at c
      exact ⟨(List.range _).map fun J => (t.slot x.i x.L J, f J), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨x, q, f, W, J, d, rfl⟩,
        fun l s y m => by obtain ⟨J, n, rfl⟩ := sl x y m; exact ⟨_, s (List.mem_map_of_mem (List.mem_range.2 (n.trans_le c))), g J (n.trans_le c)⟩⟩) U
  obtain ⟨V, b1, b2, b3⟩ := pool (A := fun x => x ∈ U ∧ t.PassShort (GSeal.prim (· ∈ D)) x ∧ (t.gf x.i).top) (P := fun v : Fin t.m × Rows.Client × List Q => ∃ x ∈ U, ∃ f W J, t.DecShort D x f W ∧ v = (x.i, W J, t.run x.i x.L J))
    (R := fun x l => ∀ y ∈ x.L, ∃ v ∈ l, t.RowB v.1 RealB v.2.1 v.2.2 ∧ ∃ J < t.bs v.1, y = item v.2.2 J) (fun x => 2 ^ (t.F x.i).gg) (fun x ⟨q, p, b⟩ => by
      obtain ⟨f, W, d, g⟩ := k x p; have c := p.1; rw [Fit, if_pos b] at g; rw [capSlot, if_pos b] at c
      refine ⟨(List.range _).map fun J => (x.i, W J, t.run x.i x.L J), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨x, q, f, W, J, d, rfl⟩, fun l s y m => ?_⟩
      obtain ⟨J, n, rfl⟩ := sl x y m
      have u := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ n.trans_le c); have v := Nat.mod_lt J (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt (n.trans_le c)))
      exact ⟨_, s (List.mem_map_of_mem (List.mem_range.2 u)), g _ u, _, v, by rw [run, item_wds v, Nat.div_add_mod]⟩) U
  refine ⟨L', V, ⟨a1, a2⟩, ⟨b1, b2⟩, ?_⟩
  rintro y (⟨_, m, r⟩ | ⟨x, m, p, n⟩)
  · exact .inl ⟨_, List.mem_append_left _ m, r⟩
  · exact (Classical.em _).elim (fun b => .inr (b3 _ (List.Subset.refl _) x m ⟨m, p, b⟩ y n)) fun b => .inl (a3 _ (List.subset_append_right _ _) x m ⟨m, p, b⟩ y n)
/-- batches in clear => bare leaves -/
theorem red1 {D} (k : t.KnowB D) (L V) : ∃ L', L'.length ≤ (V.map fun v => t.bs v.1).sum ∧ (∀ y ∈ L', ∃ v ∈ V, ∃ f J, t.Dec D (t.gf v.1).ch f ∧ y = (item v.2.2 J, f J)) ∧ ∀ y, t.EvClient (prim t.π (· ∈ D)) L V y → t.EvBase RealK (L ++ L') y := by
  refine (pool (A := fun v => v ∈ V ∧ t.RowB v.1 (prim t.π (· ∈ D)) v.2.1 v.2.2) (R := fun v l => ∀ J < t.bs v.1, t.EvBase RealK l (item v.2.2 J)) _ (fun v r => ?_) V).imp fun L' a => ⟨a.1, a.2.1, ?_⟩
  · obtain ⟨f, d, g⟩ := k.2 _ _ _ r.2
    exact ⟨(List.range _).map fun J => (item v.2.2 J, f J), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, f, J, d, rfl⟩, fun l s J n => ⟨_, s (List.mem_map_of_mem (List.mem_range.2 n)), g J n⟩⟩
  · rintro _ (⟨_, m, r⟩ | ⟨v, m, r, J, n, rfl⟩)
    exacts [⟨_, List.mem_append_left _ m, r⟩, a.2.2 _ (List.subset_append_right _ _) v m ⟨m, r⟩ J n]
/-! the test -/
variable (t) {σ τ ρ : Type}
def nvk (k : Vk) : Vk := { k with P := t.KP, f := { k.f with CB := cbQ, v := fun i => Q.of (rvL.getD i 0), th := fun i => Q.of (thL.getD i 0), cls := ((t.T k.f.tab).cls.getD · 0), ct := ctOf (t.T k.f.tab) } }
def norm : TShort := { t with toBt := t.toBt.norm, T := fun i => { t.T i with view := t.VT }, gf := fun i => { t.gf i with vk := t.nvk (t.gf i).vk } }
variable (b : AdB (t.n + 1)) (A : Fin t.m → Adv σ × σ) (i : Fin t.m)
def g1 : Bool := let y := A i; check (t.PT i) y.1 y.2 ((Top.m (t.kid (t.gf i).ch)).pg t.bv)
def g2 : Bool := let k := (t.gf i).vk; let f := k.f; decide (4 ≤ f.X ∧ 0 < f.lv.length ∧ (t.q0 i).fb = 1 ∧ ReferenceVerifier.Bot f (t.q0 i) f.lv.tail (t.gf i).lv.2 (t.gf i).lv.1) &&
  if (t.gf i).top then (sides f (t.PT i)).all id && decide (11 ≤ f.tab ∧ f.nm = 0 ∧ f.np = 2 ∧ f.ns = 2 * 2 ^ f.gg ∧ t.bat (t.gf i).ch) else k.schedB &&
    decide ((f.X ≤ 12 ∧ f.gg + 3 + k.NRB ≤ 32 ∧ f.neu ≤ f.nU ∧ f.gg + 1 ≤ f.LN ∧ f.ns = 2 ^ (f.gg + 4) ∧ 0 < f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length) ∧ t.KP.ncall ≤ 64 * f.neu)
def parts : List (Unit → Bool) := (fun _ => bitOk t.VT t.bv) :: (List.finRange t.m).flatMap fun i => [fun _ => !(t.gf i).top || t.g1 A i, fun _ => t.g2 i]
/-- The test of the whole tower -/
def ok (c : Ce) (a : AdL τ ρ) : Bool := tasks ((fun _ => t.toBt.ok b c a) :: t.norm.parts A)
variable {t b A}
attribute [local irreducible] SlotProgramsModel.check ReferenceVerifier.Bot sides Bt.ok Vk.schedB in
theorem ok_all {c} {a : AdL τ ρ} (h : t.ok b A c a = true) : t.norm.Ok ∧ c.Ok t.norm.toLf := by
  simp only [ok, tasks_iff, parts, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, true_implies, List.not_mem_nil, false_implies, implies_true, and_true] at h
  refine ⟨⟨(Bt.ok_all h.1).1, h.2.1, fun i => ?_⟩, (Bt.ok_all h.1).2⟩
  obtain ⟨a0, a1⟩ := h.2.2 i
  simp only [g2, Bool.and_eq_true, decide_eq_true_eq] at a1
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := a1
  have lv : (t.norm.F i).lv = t.norm.q0 i :: (t.norm.F i).lv.tail := by revert a2; unfold q0 F; cases (t.norm.gf i).vk.f.lv <;> simp
  refine ⟨a1, ?_⟩
  split_ifs at a4 ⊢ with o <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at a4
  · rw [o] at a0; exact ⟨fun _ => good_of_sides _ a4.1 rfl rfl ⟨lv, a3⟩ ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, a4.2, rfl, _, _, _, a0⟩
  · exact ⟨⟨⟨lv, a3⟩, ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, Vk.sched_of _ a4.1, a4.2.1⟩, rfl, a4.2.2⟩
#print axioms ok_all
#print axioms stepG
#print axioms stepH
#print axioms red2
#print axioms red1
end TShort
end TowerProofs.SliceQuantum
