import TowerProofs.GradedSteps
import TowerProofs.LiftedTopKind
import TowerProofs.LiftProgramChange
import TowerProofs.MaskedSealSoundness
/-! The seal with a table of anchors as a kind, and its step over G, with the anchor carried down to the K words of V's witness. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
theorem TowerProofs.ReferenceVerifier.Vs.CoreJ.sx {s : TowerProofs.ReferenceVerifier.Vs} (h : s.CoreJ) (la x) : (s.sx la x).CoreJ := ⟨⟨h.k.cb, h.k.sch.re _, h.k.num⟩, h.num, h.bd, h.ps⟩
open TowerProofs SlotProgramsModel KeccakPrograms in
theorem TowerProofs.KeccakPrograms.Prog.bd {U : KeccakPrograms.Prog} {la x ln pub val} (h : U.bdOk la x = true) (s : U.Sat ln pub val) : (ln x).toNat % 2 ^ la ≤ (pub 8).toNat := by
  simp only [KeccakPrograms.Prog.bdOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨l, g0, g1, w, r, m⟩, h⟩ := h; generalize U.w.size - (6 * la + 3) = b at *
  have bt : ∀ {i z}, U.mon x 1 i = some [(z, true)] → val i = if (ln x).toNat.testBit z then 1 else 0 := fun e => by rw [KeccakPrograms.Prog.mon_ok s _ _ _ e]; simp [BitVec.getLsbD]
  have b2 : ∀ {i z}, U.mon x 1 i = some [(z, true)] → val i = 0 ∨ val i = 1 := fun e => by rw [bt e]; split <;> simp
  have a : ∀ n ≤ la, num (fun k => val (b + k)) n = (ln x).toNat % 2 ^ n := fun n => by
    induction n with
    | zero => simp [num, Nat.mod_one]
    | succ n i => intro q; rw [num, i (by omega), bt (h n q).1, Nat.mod_pow_succ, ← Nat.toNat_testBit]; cases (ln x).toNat.testBit n <;> simp [add_comm]
  have u : ∀ n ≤ la, ((List.range n).map fun k => Q.of (2 ^ k) * val (b + la + k)).sum = Q.of (num (fun k => val (b + la + k)) n) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n i =>
      intro q; rw [List.range_succ, List.map_append, List.sum_append, i (by omega), num, List.map_singleton, List.sum_singleton]
      obtain e | e := b2 (h n q).2.1 <;> rw [e]
      · simp
      · rw [mul_one, add_comm, of_add (num_lt ..), if_neg one_ne_zero]
  have p := s.1 _ _ r; rw [s.2.1 _ m] at p
  simp only [wv, ReferenceVerifier.Vk.dotV_eq, List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.sum_cons, List.sum_nil, one_mul, zero_add, add_zero, s.1 _ _ w, u la le_rfl] at p
  have n := (num_lt (fun k => val (b + la + k)) la).trans_le (Nat.pow_le_pow_right two_pos l)
  rw [← a la le_rfl, ← SliceQuantum.TL.q2_of (by omega) (pub 8).isLt ((CharTwo.add_eq_zero.1 p.symm).symm.trans (by simp))]
  refine not_lt.1 fun c => ?_
  have := borrow (g := fun k => val (b + 2 * la + k)) (s.1 _ _ g0) la fun k q => have ⟨x1, x2, x3, x4, x5, x6⟩ := h k q; ⟨b2 x1, b2 x2, by
    have := s.1 _ _ x5; rw [s.2.1 _ x6] at this
    simpa only [wv, dotV, List.map_cons, List.map_nil, Prod.map, s.1 _ _ x3, s.1 _ _ x4, one_mul, add_zero] using this.symm⟩
  rw [if_pos c, s.1 _ _ g1] at this; exact zero_ne_one this
namespace TowerProofs.SliceQuantum
open ReferenceVerifier SlotProgramsModel Leaf Bt Nt
open Rgs (dK0)
/-- the four lanes after the item in the first call -/
def anc (ln : ℕ → TowerField.K) : Dg := ⟨ln 16, ln 18, ln 20, ln 22⟩
namespace Fam
open GSeal GSeal.ImagePinning AllImagesLog
variable (F : Fam) (Ψ : F.M.X → (ℕ → ℕ → TowerField.K) → Prop)
def GotX (D : TShort.LgShort) (x : F.M.X) : Prop := ∃ tr o, F.M.fmt.Acc (· ∈ D) x (F.M.ver F.p x) [] tr ⟨x, o⟩ ∧ Ψ x ((F.s x.1 x.2.i).lv ((F.t x.1).Nq.ins x.2 (F.M.fmt.tabs (· ∈ D) x tr)) o)
def KnowX (D : TShort.LgShort) : Prop := ∀ i (R : (F.t i).St → Prop) (c : Rows.D → P), (∀ d, (c d).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.PassAt (prim (· ∈ D)) ⟨i, x⟩ d) → (fdP (F.m i) c).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.GotX Ψ D ⟨i, x⟩
variable {F Ψ}
/-- G ideal, classical and quantum, for any property of the decoded tables that the trees give -/
theorem stepX {z : ℕ} (s : ∀ x : F.M.X, ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → (F.s x.1 x.2.i).p.Safe (1 / 2 ^ z) (fun T o => o.1 = (F.t x.1).Nq.stm x.2 → Ψ x ((F.s x.1 x.2.i).lv T o)) []) :
    (∀ (β : Type) (Q : ℕ) (A : OP _ _ β), (∀ ω, (A.calls (ideal.ans ω)).length ≤ Q) → ideal.Pr (fun ω => ¬ F.KnowX Ψ (ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ z) + Q ^ 2 / 2 ^ 257) ∧
    ∀ T, QGB T (¬ F.KnowX Ψ ·) (1 / 2 ^ z) := by
  have a : ∀ x, (F.p x).Safe (1 / 2 ^ z) (fun T a => ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 → Ψ x ((F.s x.1 x.2.i).lv T o)) [] := fun x => (IOP.safe_bind _ _ _).mpr <| by
    by_cases c : ((F.t x.1).gd x.2.i).adm x.2.n x.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) (s x c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
  refine ⟨fun _ _ A q => (Ideal.Pr_mono _ fun _ => mt fun k i R c u r => ?_).trans (FM.knowM a (by positivity) A q), fun T => QGB.imp (P := (¬ F.M.Know F.p _ ·)) (FM.knowB a (by positivity) T) fun D => mt fun k i R c u r => ?_⟩
  all_goals
    obtain ⟨y, t, r⟩ := imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := ((F.ok i).2 x.i).run ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f a _ rfl rfl⟩
end Fam
namespace TL
/-- three entries a slot: D, item S, the bound; unused slots repeat the last cell -/
def sl3 (n : ℕ) (v : Array Dg) (J : ℕ) : Dg := let j := 2 * min (J / 3) (n - 1); if J % 3 < 2 then v.getD (j + J % 3) ⟨0, 0, 0, 0⟩ else ⟨.ofNat 64 (bnd (2 * n) v j), 0, 0, 0⟩
/-- the slots; then the table, the last anchor repeated -/
def stX (ns la n : ℕ) (L : List Dg) : List Q := let v := L.toArray; wds ((List.range (ns / 2)).map (sl3 n v)) ++ wds ((List.range (2 ^ la)).map fun j => v.getD (2 * n + min j (naL (2 * n) v - 1)) ⟨0, 0, 0, 0⟩)
/-- two items a slot -/
def twoIn (k : Vk) : Vk := { k with f := { k.f with ns := 2 * 2 ^ (k.f.gg + 4) } }
theorem twoIn_ni (k) : (twoIn k).ni = 2 := Nat.mul_div_cancel _ (Nat.two_pow_pos _)
variable (t : TL) (a : Hd) (k : Vk) (la : ℕ) (em : ℕ → KeccakPrograms.Emb)
def tabD {c : ℕ} (tv : ℕ → List (List Q) → Q) (ref : Unit → List ReferenceVerifier.Ins) : GD (c + 1) :=
  ⟨a.fd, a.id, a.skip, 2, 0, (· % 2), dpO k.f, fun l => if l = 0 then 66 else nwO k.f l, fun n L => (6 * n ≤ k.f.ns ∧ n ≤ 128 * k.f.NE) ∧ 0 < naL (2 * n) L.toArray ∧ naB (2 * n) la L, stX k.f.ns la, tv, ref, 0⟩
/-- word J of the list has a table of lane J mod 2 on true calls; in lane V the anchor lanes hold a listed anchor within the bound -/
def FitX (n : ℕ) (L : List Dg) (f : ℕ → ℕ → TowerField.K) : Prop := ∀ J < 2 * n, ∀ y, L[J]? = some y → (t.lf (J % 2)).Row RealK y (f J) ∧ (J % 2 = 0 → anc (f J) ∈ tabU (2 * n) L J)
def OkX : Prop := t.Un { twoIn k with P := k.P.cut (k.P.n0 la) } id em ∧ (k.ni = 3 ∧ k.f.ns = 3 * 2 ^ (k.f.gg + 4) ∧ (em 0).c0 = 0 ∧ 0 < (t.lf 0).KP.ncall) ∧ ∃ x u v, (k.P.lfOk la x u v && (k.P.cut (k.P.n0 la)).bdOk la x) = true
variable {t a k la em}
theorem tab_safe {O} {p : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) (List TowerField.K × O)} {ex : _ → _ → ℕ → ℕ → TowerField.K} (o : t.OkX k la em) (s : p.Safe (1 / 2 ^ (128 + k.f.X)) (fun T w => let x := TowerProofs.tr dK0 (k.f.ns + 2 * 2 ^ la) w.1; ∀ J < 128 * k.f.NE, J < 2 ^ (k.f.gg + 3) →
    (∃ val, (k.P.withT la fun i => x (k.f.ns + i)).Sat (ex T w J) (Vk.pubK x (k.ni * J)) val) ∧ ∀ t < 64 * k.f.neu, (KeccakPrograms.gate (ex T w J) t).2 = KeccakPerm.f (KeccakPrograms.gate (ex T w J) t).1) []) {n L} (c : (6 * n ≤ k.f.ns ∧ n ≤ 128 * k.f.NE) ∧ 0 < naL (2 * n) L.toArray) :
    p.Safe (1 / 2 ^ (128 + k.f.X)) (fun T w => w.1 = fl (stX k.f.ns la n L) → t.FitX n L (t.lz (twoIn k) id em (ex T w))) [] := by
  obtain ⟨u, ⟨n3, e, c0, nc⟩, _, _, _, lf⟩ := o; obtain ⟨lf, bo⟩ := Bool.and_eq_true_iff.1 lf; have n2 := twoIn_ni k
  refine IOP.Safe.mono le_rfl (fun T w _ y s J l z m => ?_) s
  rw [pow_succ] at e
  obtain ⟨⟨val, y⟩, g⟩ := y (J / 2) (by omega) (by omega)
  have q : (wds ((List.range (k.f.ns / 2)).map (sl3 n L.toArray))).length = k.f.ns := by simp only [wds_len, List.length_map, List.length_range]; omega
  have d : TowerProofs.tr dK0 (k.f.ns + 2 * 2 ^ la) w.1 = ((stX k.f.ns la n L).getD · 0) := funext fun i => by
    rw [TowerProofs.tr, trunc, s, dK0, toQ_fl']; exact ite_eq_left_iff.2 fun c => (List.getD_eq_default _ _ (by rw [stX, List.length_append, q]; simpa [wds_len] using c)).symm
  have := Lf.row_of (S := wds ((List.range (k.f.ns / 2)).map (sl3 n L.toArray))) (u.2.2 (J % 2) (show _ < (twoIn k).ni by omega)).2 (KeccakPrograms.Prog.cut_sat y) g u.2.1 fun i _ => by rw [d, n3]; exact (List.getD_append _ _ _ _ (by omega)).symm
  rw [n3, item_wds (by omega), sl3, if_pos (by omega), show 2 * min _ _ + _ = J by omega, show L.toArray.getD J _ = z by simp [m]] at this
  refine ⟨by rwa [lz, n2], fun v => ?_⟩
  obtain ⟨j, b, jx, x⟩ := KeccakPrograms.Prog.lx lf y
  have bj := jx ▸ KeccakPrograms.Prog.bd bo (KeccakPrograms.Prog.cut_sat y)
  have bl : bnd (2 * n) L.toArray J < 2 ^ 16 := Nat.mod_lt _ (by omega)
  have p8 := congrArg (·.a) (item_wds (f := sl3 n L.toArray) (show 3 * (J / 2) + 2 < k.f.ns / 2 by omega))
  rw [sl3, if_neg (by omega), show 2 * min _ _ = J by omega] at p8
  rw [Vk.pubK, if_pos rfl, d, n3, stX] at bj; beta_reduce at bj
  rw [List.getD_append _ _ _ _ (by omega), show 2 * (3 * (J / 2)) + 8 / 2 = 2 * (3 * (J / 2) + 2) from rfl, show KeccakPrograms.lo _ = _ from p8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at bj
  have i := item_wds (f := fun j => L.toArray.getD (2 * n + min j (naL (2 * n) L.toArray - 1)) ⟨0, 0, 0, 0⟩) b
  have r : ∀ i < 50, t.lz (twoIn k) id em (ex T w) J i = ex T w (J / 2) i := fun i _ => by rw [lz, n2, v]; exact congrArg _ ((if_pos (by show i < 50 * (t.lf 0).KP.ncall; omega)).trans (by rw [c0]; rfl))
  simp only [d, stX, List.getD_append_right _ _ _ _ (q.le.trans (Nat.le_add_right ..)), q, Nat.add_sub_cancel_left] at x
  rw [show anc _ = _ from (pq_inj (by rw [pq_item, anc, r _ (by omega), r _ (by omega), r _ (by omega), r _ (by omega)]; exact Prod.ext (x 0 two_pos) (x 1 one_lt_two))).trans i]
  have ln : 2 * n + naL (2 * n) L.toArray ≤ L.length := by have := c.2; unfold naL at this ⊢; rw [List.size_toArray] at this ⊢; omega
  refine List.mem_of_getElem? (i := min j (naL (2 * n) L.toArray - 1)) ?_
  rw [tabU, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]; simp [show 2 * n + min j (naL (2 * n) L.toArray - 1) < L.length by omega]
theorem tab_law {O p ex tv ref} (o : t.OkX k la em) (r : ∀ ρ x, ∃ w : O, (cx0 1024 tv ρ x).Run p (ref ()) (x, w)) (s : ∀ n L, (6 * n ≤ k.f.ns ∧ n ≤ 128 * k.f.NE) ∧ 0 < naL (2 * n) L.toArray → p.Safe (1 / 2 ^ (128 + k.f.X)) (fun T w => w.1 = fl (stX k.f.ns la n L) → t.FitX n L (t.lz (twoIn k) id em (ex T w))) []) :
    Law t (tabD a k la tv ref) (t.sealS (twoIn k) id em p ex) := ⟨r, fun n L c => have c := of_decide_eq_true c; IOP.Safe.mono (eps o.1.1) (fun T w _ y e z m => have ⟨J, l, v, x⟩ := its_mem m
      ⟨z, rfl, .inl ⟨v ▸ (o.1.2.2 _ (show J % 2 < (twoIn k).ni by rw [twoIn_ni]; omega)).1, J, v ▸ (y e J l _ x).1⟩⟩) (s n L ⟨c.1, c.2.1⟩), nofun⟩
variable (t la em) in
noncomputable def sealX (s : Vs) (L U Z : VO.Lu × LvC) (r : List (VO.Lu × LvC)) : GS := let n := s.k.f.ns + 2 * 2 ^ la; t.sealS (twoIn s.k) id em (s.VX (coin0 1024) dK0 (s.sx la) n L U Z r) (s.exX (coin0 1024) dK0 (s.sx la) n L U Z r)
theorem sealX_law {s : Vs} {L U Z r} (g : s.GoodX (s.sx la) L U Z r) (o : t.OkX s.k la em) : let d := tabD a s.k la (s.tvX L.1 U.1 Z.1 (r.map (·.1)) (s.sx la)) fun _ => s.refX L.1 U.1 Z.1 (r.map (·.1)) (s.k.f.ns + 2 * 2 ^ la); let x := t.sealX la em s L U Z r
    (Law t d x ∧ 4 ≤ s.k.f.X) ∧ ∀ n l, d.adm n l → x.p.Safe (1 / 2 ^ (128 + s.k.f.X)) (fun T w => w.1 = fl (d.stm n l) → t.FitX n l (x.lv T w)) [] :=
  have y := fun n l => tab_safe (n := n) (L := l) o (IOP.Safe.mono le_rfl (fun _ _ _ y J l u => ⟨⟨_, (y J l u).1⟩, (y J l u).2⟩) (Vs.safeX dK0 g (c := coin0 1024) (by show 4096 ≤ 1 + 4 * 1024; omega)))
  ⟨⟨tab_law o (fun ρ x => Vs.runX (C := cx0 1024 _ ρ x) rfl) y, o.1.1⟩, fun n l c => have c := of_decide_eq_true c; y n l ⟨c.1, c.2.1⟩⟩
#print axioms sealX_law
#print axioms Fam.stepX
end TL
end TowerProofs.SliceQuantum
