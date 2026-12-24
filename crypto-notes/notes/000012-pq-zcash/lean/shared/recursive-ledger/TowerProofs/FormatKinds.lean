import TowerProofs.ShortTowerLanes
import TowerProofs.SmallSealSoundness
/-! Kinds of formats under G with their Law: seals (the Keccak verifier, or plain layers on a packed table), the plain top; the tests. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
open Classical
namespace TowerProofs.SliceQuantum.TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0 clK)
/-- digest, number, lanes absorbed in the statement's place, fillers, certificates -/
structure Hd where
  fd : Rows.D
  (id skip : ℕ)
  pad : List Dg → ℕ → Dg
  c : (LvC ⊕ UdC) × List LvC
abbrev q0 (f : ReferenceVerifier.Fmt) : ReferenceVerifier.Lv := f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
def dpO (f : ReferenceVerifier.Fmt) (l : ℕ) : ℕ := let q := f.lv.getD l ⟨0, 0, 0, 0, 0, 0, 0⟩; q.lk + lg q.nco
def nwO (f : ReferenceVerifier.Fmt) (l : ℕ) : ℕ := if l = 0 then 64 else 2 * 2 ^ (f.lv.getD l ⟨0, 0, 0, 0, 0, 0, 0⟩).fb
/-- n slots from slot o -/
def Hd.run (a : Hd) (L : List Dg) (o n : ℕ) : List Q := let v := L.toArray; wds ((List.range n).map fun J => if h : o + J < v.size then v[o + J] else a.pad L (o + J))
theorem its_mem {c} {d : GD c} {n L y} (m : y ∈ d.its n L) : ∃ J < d.k * n, y.1 = d.ty J ∧ L[J]? = some y.2 := by
  obtain ⟨x, u, rfl⟩ := List.mem_map.1 m
  have := List.mem_zipIdx_iff_getElem?.1 u; rw [List.getElem?_take] at this
  exact ⟨x.2, (Option.ite_none_right_eq_some.1 this).1, rfl, (Option.ite_none_right_eq_some.1 this).2⟩
theorem Hd.item {a : Hd} {L o n J y} (l : J < n) (e : L[o + J]? = some y) : item (a.run L o n) J = y := by
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 e; rw [run, item_wds l]; exact dif_pos u
theorem Hd.len (a : Hd) (L o n) : (a.run L o n).length = 2 * n := by simp [run, wds_len]
variable (t : TL) (a : Hd) (k : Vk) (la : ℕ → ℕ) (em : ℕ → KeccakPrograms.Emb)
def sealD {n : ℕ} (tv : ℕ → List (List Q) → Q) (ref : Unit → List ReferenceVerifier.Ins) : GD (n + 1) :=
  ⟨a.fd, a.id, a.skip, k.ni, 0, fun J => la (J % k.ni), dpO k.f, nwO k.f, fun n L => 2 * (k.ni * n) ≤ k.f.ns ∧ L.length = k.ni * n, fun _ L => a.run L 0 (k.f.ns / 2), tv, ref, 0⟩
def sealS {O : Type} (p : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) (List TowerField.K × O)) (ex : List (Tab (List TowerField.K)) → List TowerField.K × O → ℕ → ℕ → TowerField.K) : GS :=
  ⟨O, p, fun T o => t.lz k la em (ex T o), fun _ _ _ _ _ => (⟨fun _ _ _ _ => false, fun _ _ => false⟩, []), fun _ _ => False, fun _ _ y u => u = y⟩
noncomputable def sealA : GS := t.sealS k la em (k.VK (coin0 1024) dK0 (q0 k.f) k.f.lv.tail a.c.1 a.c.2) fun T o J => (clK 1024 k (q0 k.f) k.f.lv.tail a.c.1 a.c.2 (fun _ => ()) T o J).ln
noncomputable def sealB (s : Vs) : GS := t.sealS s.k la em (s.VS (coin0 1024) dK0 (q0 s.k.f) s.k.f.lv.tail a.c.1 a.c.2) (s.ex (coin0 1024) dK0 (q0 s.k.f) s.k.f.lv.tail a.c.1 a.c.2)
noncomputable def sealC (s : Vs) (L Z : VO.Lu × LvC) (r : List (VO.Lu × LvC)) : GS := t.sealS s.k la em (s.VU (coin0 1024) dK0 L Z r) (s.exU (coin0 1024) dK0 L Z r)
variable (f : ReferenceVerifier.Fmt) (x : Fin (t.n + 1))
def topD : GD (t.n + 1) := let b := t.ns x / 2
  ⟨a.fd, a.id, a.skip, 1, 2 ^ f.gg, fun J => t.la x (J % (t.vk x).ni), dpO f, nwO f, fun n L => n ≤ 2 ^ f.gg * b ∧ L.length = n, fun _ L => wds ((List.range (2 ^ f.gg)).map fun j => digR (t.rk x) (a.run L (b * j) b)), t.tv, fun _ => f.ref, x⟩
noncomputable def tb : TowerProofs.T2 Q := epsilon fun TB => Tabs f (t.T f.tab) TB t.tv
/-- the middle game's check of a batch: the top's rows hold on the client, its calls and the digest of the statement are in B -/
noncomputable def topS : GS := let P := t.T f.tab; let c := coin0 1024
  ⟨_, VQ c dK0 f P (t.tb f) (q0 f) f.lv.tail a.c.1 a.c.2, fun _ _ _ _ => 0,
    fun _ L T o j => ((kl f).cl ((c.core f.X dK0 ((kl f).sys P) (f.LN + 10) (lv0 c dK0 f (q0 f) a.c.1) (lvs c dK0 f 1 f.lv.tail a.c.2)).X T o) j, a.run L (t.ns x / 2 * j) (t.ns x / 2)),
    fun B m => ∃ pub, P.Sat (wd m.1 pub) ∧ P.Tru t.tv (wd m.1 pub) ∧ (∀ c e, P.ct[ctq P.inb c]? = some e → B (Rows.gate (m.1.cal c) e)) ∧ Dig B (t.rk x) m.2 [pub 1, pub 2], fun _ _ y u => u = y⟩
structure OkT : Prop where
  good : ∀ TB, ReferenceVerifier.Good f (t.T f.tab) TB (q0 f) f.lv.tail a.c.1 a.c.2
  num : 4 ≤ f.X ∧ 11 ≤ f.tab ∧ f.nm = 0 ∧ f.np = 2 ∧ f.ns = 2 * 2 ^ f.gg ∧ t.bat x
  txt : (t.T f.tab).view = t.VT ∧ bitOk t.VT t.bv = true ∧ ∃ (σ : Type) (A : Adv σ) (s : σ), check (t.T f.tab) A s ((Top.m (t.kid x)).pg t.bv) = true
variable {t a k la em f x}
theorem seal_law {O p ex tv ref} (u : t.Un k la em) (e : k.f.ns = k.ni * 2 ^ (k.f.gg + 4)) (r : ∀ ρ x, ∃ o : O, (cx0 1024 tv ρ x).Run p (ref ()) (x, o)) (s : p.Safe (1 / 2 ^ (128 + k.f.X)) (fun T o => ∀ J < 2 ^ (k.f.gg + 3),
    k.P.Sat (ex T o J) (Vk.pubK (dK0 o.1) (k.ni * J)) (k.wval (ex T o J) (Vk.pubK (dK0 o.1) (k.ni * J))) ∧ ∀ t < 64 * k.f.neu, (KeccakPrograms.gate (ex T o J) t).2 = KeccakPerm.f (KeccakPrograms.gate (ex T o J) t).1) []) :
    Law t (sealD a k la tv ref) (t.sealS k la em p ex) k.f.X := ⟨r, fun n L c => IOP.Safe.mono le_rfl (fun T o _ y s z m => by
  obtain ⟨J, l, v, w⟩ := its_mem m; have c := (of_decide_eq_true c).1; change _ < k.ni * n at l
  have := u.rows e y J (by omega)
  rw [show o.1 = fl (a.run L 0 (k.f.ns / 2)) from s, words_fl ((a.len ..).trans (by rw [pow_succ, ← mul_assoc] at e; omega)), show item _ J = z.2 from Hd.item (by omega) (by rwa [zero_add])] at this
  exact ⟨z, rfl, .inl ⟨v ▸ this.1, J, v ▸ this.2⟩⟩) s, nofun⟩
theorem sealA_law (tv) (g : k.GoodU (q0 k.f) k.f.lv.tail a.c.1 a.c.2) (u : t.Un k la em) : Law t (sealD a k la tv fun _ => k.ref) (t.sealA a k la em) k.f.X :=
  seal_law u g.num.2.2.2.2.1 (fun ρ x => Vk.runU (C := cx0 1024 tv ρ x) g) (clU_ok g)
theorem sealB_law {s : Vs} (g : s.GoodU (q0 s.k.f) s.k.f.lv.tail a.c.1 a.c.2) (u : t.Un s.k la em) : Law t (sealD a s.k la s.tv fun _ => s.ref) (t.sealB a la em s) s.k.f.X :=
  seal_law u g.k.num.2.2.2.2.1 (fun ρ x => Vs.runS g (C := cx0 1024 s.tv ρ x) fun _ _ => rfl) (Vs.safeS dK0 g (by show 4096 ≤ 1 + 4 * 1024; omega))
theorem sealC_law {s : Vs} {L Z r} (g : s.GoodP L Z r) (u : t.Un s.k la em) : Law t (sealD a s.k la (s.tvU L.1 (r.map (·.1)) Z.1) fun _ => s.refU L.1 Z.1 (r.map (·.1))) (t.sealC la em s L Z r) s.k.f.X :=
  seal_law u g.1.k.num.2.2.2.2.1 (fun ρ x => Vs.runU g (C := cx0 1024 _ ρ x) rfl) (Vs.safeU dK0 g (by show 4096 ≤ 1 + 4 * 1024; omega))
theorem tabs (o : 11 ≤ f.tab) : Tabs f (t.T f.tab) (t.tb f) t.tv :=
  epsilon_spec (tabs_ex t.tab (fun i => by unfold Nt.tab; split; exacts [ProgramTables.tabN_ml ‹_›, ProgramTables.tabP_ml _ _]) (fun i l => funext fun _ => if_pos l) (funext fun _ => if_neg (by omega)))
theorem dig_real {r S} (h : 0 < S.length ∧ S.length ≤ 65536 ∧ r < 65536) : Dig RealB r S (wds [digR r S]) := by
  refine ⟨rfl, ?_, h⟩
  simp only [wds, List.flatMap_singleton, dq, d2, List.getD_cons_zero, List.getD_cons_succ, lo_q2, hi_q2]
  refine OP.runs_of_calls _ _ ?_
  generalize digP _ _ _ _ = p
  induction p with
  | ret => nofun
  | ask _ _ ih => exact List.forall_mem_cons.2 ⟨rfl, ih _⟩
/-- item J of a list that is cut in runs of one batch each -/
theorem cov_run (o : t.OkU x) {S J y} (e : item S (J % (t.ns x / 2)) = y) : 2 * (t.ns x / 2) = t.ns x ∧ t.Cov x S (t.la x (J % (t.vk x).ni), y) := by
  have n : t.ns x = _ := o.good.num.2.2.2.2.1; rw [pow_succ, ← mul_assoc] at n
  have := Nat.mod_lt J (show 0 < t.ns x / 2 by have := o.num; omega)
  exact ⟨by omega, J % (t.ns x / 2), by omega, by rw [e, Nat.mod_mod_of_dvd _ ⟨2 ^ ((t.vk x).f.gg + 3), by omega⟩]⟩
theorem top_law (h : t.Ok) (o : t.OkT a f x) : Law t (t.topD a f x) (t.topS a f x) f.X := by
  obtain ⟨n0, n5, n1, n2, n3, n4⟩ := o.num; have b := h.1.2 x n4
  refine ⟨fun ρ y => runQ (cx0 1024 t.tv ρ y) (o.good _) (tabs n5), fun n L c => IOP.Safe.mono le_rfl (fun T e _ y s z m => ⟨z, rfl, .inr ?_⟩) (safeQ dK0 (o.good _) (by show 4096 ≤ 1 + 4 * 1024; omega) (tabs n5)), ?_⟩
  · obtain ⟨J, l, v, w⟩ := its_mem m; have c := (l.trans_eq (one_mul n)).trans_le (of_decide_eq_true c).1
    have u := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ c)
    have g := cov_run b (a.item (L := L) (o := t.ns x / 2 * (J / (t.ns x / 2))) (Nat.mod_lt J (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt c))) (by rwa [Nat.div_add_mod]))
    obtain ⟨r1, r2, r3⟩ := y.2 _ u
    refine ⟨_, u, ⟨_, r2, r3, fun c d e => Rows.n4_sound _ _ (r1 c d e), ?_⟩, (Prod.ext v rfl : z = (_, z.2)) ▸ g.2⟩
    rw [show [pubV f (words dK0 f e.1) (J / (t.ns x / 2)) 1, pubV f (words dK0 f e.1) (J / (t.ns x / 2)) 2] = dgs (words dK0 f e.1) (J / (t.ns x / 2)) by simp [pubV, n1, n2, dgs, Nat.mul_comm], s, words_fl (by simp [topD, wds_len, n3])]
    exact (dgs_wds u).symm ▸ dig_real (S := a.run L _ _) (by have := b.num; rw [a.len]; omega)
  · rintro B m j ⟨pub, r2, r3, g, d⟩
    obtain ⟨v, bt, _, _, _, c⟩ := o.txt
    obtain ⟨par, S', l, e, d'⟩ := client_sem (N := t.NN) c (v ▸ bt) (v ▸ regd h n4) _ _ r2 r3 g
    obtain rfl : par = [] := have ⟨_, _, _, s, _⟩ := e; s.elim (·.2) fun n => absurd rfl n.1
    exact j _ _ _ _ d' d ▸ ⟨n4, _, _, zx, v ▸ e⟩
/-! the tests; constants are set by nF, nP, norm -/
def nF (f : ReferenceVerifier.Fmt) : ReferenceVerifier.Fmt := { f with CB := cbQ, v := fun i => Q.of (rvL.getD i 0), th := fun i => Q.of (thL.getD i 0) }
def nP (P : Prog) (f : ReferenceVerifier.Fmt) : ReferenceVerifier.Fmt := { nF f with cls := (P.cls.getD · 0), ct := ctOf P }
def lvB (f : ReferenceVerifier.Fmt) (c : (LvC ⊕ UdC) × List LvC) : Bool := decide (0 < f.lv.length ∧ (q0 f).fb = 1 ∧ ReferenceVerifier.Bot f (q0 f) f.lv.tail c.2 c.1)
def gU (k : Vk) (c : (LvC ⊕ UdC) × List LvC) : Bool := let f := k.f
  lvB f c && k.schedB && decide (f.X ≤ 12 ∧ f.gg + 3 + k.NRB ≤ 32 ∧ f.neu ≤ f.nU ∧ f.gg + 1 ≤ f.LN ∧ f.ns = k.ni * 2 ^ (f.gg + 4) ∧ 0 < f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length)
instance : Decidable (t.Un k la em) := by unfold Un; infer_instance
attribute [local irreducible] ReferenceVerifier.Bot in
theorem lv_of {c} (h : lvB f c = true) : f.lv = q0 f :: f.lv.tail ∧ (q0 f).fb = 1 ∧ ReferenceVerifier.Bot f (q0 f) f.lv.tail c.2 c.1 := have a := of_decide_eq_true h; ⟨by have := a.1; revert this; unfold q0; cases f.lv <;> simp, a.2⟩
attribute [local irreducible] lvB Vk.schedB in
theorem gU_ok {c} (e : k.f = nF k.f) (h : gU k c = true) : k.GoodU (q0 k.f) k.f.lv.tail c.1 c.2 := by
  simp only [gU, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨lv_of h.1.1, by rw [e]; exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, Vk.sched_of _ h.1.2, h.2⟩
variable (t a f x) {σ τ ρ : Type}
def norm : TL := { t with lf := fun j => (t.lf j).norm, tbl := fun x => tb1 (t.rk x) fun l => (t.tbl x l).elim id id, vk := fun x => { t.vk x with f := nF (t.vk x).f }, T := fun i => { t.T i with view := t.VT } }
def u3 : Bool := (after (t.body x)).isEmpty && okH (t.ro x) (t.tbl x) kk 1024 (t.rk x) (t.body x) 0 0 [] 0 false && gU (t.vk x) (t.lv x) && decide (t.Un (t.vk x) (t.la x) (t.em x) ∧ t.rk x < 65536 ∧ 0 < t.ns x ∧ t.ns x ≤ 65536)
/-- leaves and batches -/
def parts (b : AdB (t.n + 1)) (a : ℕ → AdL τ ρ) : List (Unit → Bool) := (fun _ => decide (t.n < 2 ^ 16)) ::
  ((List.range t.nL).flatMap fun j => (t.lf j).parts (a j)) ++ (List.finRange (t.n + 1)).flatMap fun x => [fun _ => !t.bat x || t.t2 b x, fun _ => !t.bat x || t.u3 x]
def partsT (A : Unit → Adv σ × σ) : List (Unit → Bool) := [fun _ => let y := A (); check (t.T f.tab) y.1 y.2 ((Top.m (t.kid x)).pg t.bv),
  fun _ => bitOk t.VT t.bv && lvB f a.c && (sides f (t.T f.tab)).all id && decide (4 ≤ f.X ∧ 11 ≤ f.tab ∧ f.nm = 0 ∧ f.np = 2 ∧ f.ns = 2 * 2 ^ f.gg ∧ t.bat x)]
variable {t a f x}
attribute [local irreducible] ReferenceVerifier.agree Tag.tagK okH gU Vk.ref Lf.parts Un in
theorem ok_of {b} {a : ℕ → AdL τ ρ} (h : ∀ f ∈ t.norm.parts b a, f () = true) : t.norm.Ok := by
  simp only [parts, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_finRange, List.mem_range, true_implies, List.not_mem_nil, false_implies, implies_true, and_true, decide_eq_true_eq] at h
  refine ⟨⟨⟨h.1.1, fun x _ _ => tb1_one (rk := t.rk x) (dp := fun l => (t.tbl x l).elim id id)⟩, fun x o => ?_⟩, fun j l => ⟨Lf.ok_of rfl (h.1.2 j l), trivial⟩⟩
  have := h.2 x
  simp only [o, Bool.not_true, Bool.false_or, t2, u3, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a1, a2⟩, ⟨a3, a5⟩, a6⟩ := this
  exact ⟨gU_ok rfl a5, a6.1, a6.2, a3, ⟨_, _, _, _, a1⟩, a2.1, _, _, a2.2⟩
attribute [local irreducible] SlotProgramsModel.check lvB sides in
theorem okT_of {A : Unit → Adv σ × σ} (v : (t.T f.tab).view = t.VT) (e : f = nP (t.T f.tab) f) (h : ∀ g ∈ t.partsT a f x A, g () = true) : t.OkT a f x := by
  simp only [partsT, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun _ => good_of_sides _ h.2.1.2 (by rw [e]; rfl) (by rw [e]; rfl) (lv_of h.2.1.1.2) (by rw [e]; exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩), h.2.2, v, h.2.1.1.1, _, _, _, h.1⟩
#print axioms sealA_law
#print axioms sealB_law
#print axioms sealC_law
#print axioms top_law
#print axioms ok_of
#print axioms okT_of
end TowerProofs.SliceQuantum.TL
