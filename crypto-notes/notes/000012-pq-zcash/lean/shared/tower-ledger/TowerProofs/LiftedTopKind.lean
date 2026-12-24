import TowerProofs.FormatKinds
import TowerProofs.MaskedTopTwoLanes
/-! The top of the tower (masked, two lanes, lift on the first; fp = the list in any order within its lane) as a kind. The calls of the lift stay real: the oracle of the batch is asked on its own slice only. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs
theorem BlakeCipher.Ex.slice {π n0 α} {N : BlakeCipher.NF π n0} {B C : Rows.In × Rows.Out → Prop} (k : ∀ g : Rows.In × Rows.Out, g.1.ct.d = SlotProgramsModel.LF → (B g ↔ C g)) {f p st pe rd off rts} {a : α} (h : BlakeCipher.Ex B N f p st pe rd off rts a) : BlakeCipher.Ex C N f p st pe rd off rts a := by
  have g : ∀ {z : Rows.In} {s}, BlakeCipher.srt π z.ct = s → s.g = true → z.ct.d = SlotProgramsModel.LF := fun a b => (BlakeCipher.isG (a ▸ b)).2.2
  have ch : ∀ {o s d}, BlakeCipher.Ch π B o s d → BlakeCipher.Ch π C o s d := fun c => by
    induction c with
    | col0 a m => exact .col0 a ((k _ (g a rfl)).1 m)
    | col _ a m i => exact .col i a ((k _ (g a rfl)).1 m)
    | digBase a b m => exact .digBase a b ((k _ (g a rfl)).1 m)
    | dig _ a m i => exact .dig i a ((k _ (g a rfl)).1 m)
  have fl : ∀ {t s l z}, BlakeCipher.Fl π B t s l z → BlakeCipher.Fl π C t s l z ∧ z.ct.d = SlotProgramsModel.LF := fun c => by
    induction c with
    | last a b t => exact ⟨.last a b t, g a rfl⟩
    | more a b m _ i => exact ⟨.more a b ((k _ (g a rfl)).1 m) i.1, i.2⟩
  induction h with
  | ret => exact .ret
  | send m l _ i => exact .send m l i
  | commit r o l _ i => exact .commit r o l i
  | coin a e m _ i => exact .coin (fl a).1 e ((k _ (fl a).2).1 m) fun c x => i c ⟨x.1, fun j t y u v => x.2 j t y u ((k _ (fl a).2).1 v)⟩
  | @read l _ _ _ _ _ _ _ _ _ _ e o _ i =>
    refine .read e ?_ i; clear e
    generalize N.tb f l = x at o; obtain ⟨d | _, _⟩ := x; swap; exact o.imp fun _ y => ⟨ch y.1, y.2⟩
    unfold BlakeCipher.Opn at o ⊢; dsimp only at o ⊢; generalize d + 1 = d at o ⊢
    induction o with
    | col c e t => exact .col (ch c) e t
    | node _ a t m i => exact .node i a t ((k _ (g a rfl)).1 m)
namespace SliceQuantum.TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
def pq (y : Dg) : Q × Q := (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)
/-- items, zeros to N, anchors filled with the first -/
def slL (N n : ℕ) (v : Array Dg) (J : ℕ) : Dg := let z := ⟨0, 0, 0, 0⟩; if J < N then if J < n then v.getD J z else z else v.getD (n + (J - N)) (v.getD n z)
variable (t : TL) (fd : Rows.D) (id skip : ℕ) (u : TopL) (x : Fin (t.n + 1)) (h : Q × Q) (sf : List Fm)
def liftD {c : ℕ} (la : ℕ → ℕ) (tv : ℕ → List (List Q) → Q) (x : Fin c) (fp := false) : GD c := let N := 2 ^ (u.f.gg + u.lb)
  ⟨fd, id, skip, 1, 2 ^ u.f.gg, fun J => la (J % 2), dpO u.f, fun l => if l = 0 then 76 else nwO u.f l, fun n L => n ≤ N ∧ n % 2 = 0 ∧ n < L.length ∧ L.length ≤ n + 2 ^ u.la ∧ ⟨0, 0, 0, 0⟩ ∉ L.take n,
    fun n L => let v := L.toArray; wds ((List.range (N + 2 ^ u.la)).map (slL N n v)), tv, fun _ => if fp then u.refS else u.ref, x⟩
/-- behind a word D of the first lane stands the item H(h | D | A), real BLAKE3, for an anchor A of the SAME statement -/
noncomputable def liftS (fp := false) : GS := ⟨_, if fp then u.VS (t.tb u.f) else u.V (t.tb u.f), fun _ _ _ _ => 0, fun _ _ T o k => (u.cl T o k, u.P.rdS sf (wd (u.cl T o k) 0)),
  fun B m => u.P.Sat (wd m.1 0) ∧ (∀ c d, u.P.ct[ctq u.P.inb c]? = some d → let g := Rows.gate (m.1.cal c) d; if g.1.ct.d = LF then B g else RealB g) ∧ m.2 = u.P.rdS sf (wd m.1 0),
  fun n L y v => v.1 = y.1 ∧ if y.1 = t.la x 0 then ∃ A ∈ L.drop n, Hsh RealB h (pq y.2) (pq A) (pq v.2) else v.2 = y.2⟩
structure OkL : Prop where
  top : u.Ok
  num : 4 ≤ u.f.X ∧ 11 ≤ u.f.tab ∧ t.bat x ∧ (t.vk x).ni = 2 ∧ t.la x 1 ≠ t.la x 0 ∧ t.ns x = 2 * 2 ^ u.lb
  txt : u.P = t.T u.f.tab ∧ u.P.view = t.VT ∧ ∃ (σ : Type) (A : Adv σ) (s : σ), checkL u.P A s (t.kid x) (t.fd x) h u.la sf = true
variable {t u x h sf}
theorem pq_item (S i) : pq (item S i) = SlotProgramsModel.pr S i := Prod.ext (q2_eta _) (q2_eta _)
theorem pq_inj {a b : Dg} (e : pq a = pq b) : a = b := by
  have := congrArg (fun y : Q × Q => dg y.1 y.2) e; simpa only [pq, dg, cvD, d2, lo_q2, hi_q2] using this
theorem lift_law (k : t.Ok) (o : t.OkL u x h sf) {fp : Bool} (os : fp → u.OkS) : Law t (liftD fd id skip u (t.la x) t.tv x fp) (t.liftS u x h sf fp) u.f.X := by
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := o.num; obtain ⟨e1, e2, _, _, _, c⟩ := o.txt
  have cl := fun B => clientL (N := t.NN) (tv := t.tv) (B := B) c (e2 ▸ regd k n2) rfl
  have p : 2 ∣ 2 ^ u.lb := ⟨2 ^ ((t.vk x).f.gg + 3), by have : t.ns x = _ := (k.1.2 x n2).good.num.2.2.2.2.1; rw [n3, pow_succ] at this; omega⟩
  have sa : (if fp then u.VS (t.tb u.f) else u.V (t.tb u.f)).Safe (1 / 2 ^ (128 + u.f.X)) (fun T w => ∀ J < 2 ^ (u.f.gg + u.lb), ∃ j < 2 ^ u.f.gg, ∃ i < 2 ^ u.lb, i % 2 = J % 2 ∧
      (∀ c d, u.P.ct[ctq u.P.inb c]? = some d → RealB (Rows.gate ((u.cl T w j).cal c) d)) ∧ u.P.Sat (wd (u.cl T w j) 0) ∧ KL.Item u.P u.la (fun a => prS dK0 w.1 (2 ^ (u.f.gg + u.lb) + a)) (wd (u.cl T w j) 0) i (prS dK0 w.1 J)) [] := by
    split
    · exact IOP.Safe.mono le_rfl (fun T w _ y J l => have ⟨j, a, i, b, c, d⟩ := y.2.mem (os ‹_›).2.2.2 l; ⟨j, a, i, b, c, (y.1 j a).1, (y.1 j a).2, d⟩) (TopL.safeS (os ‹_›))
    · refine IOP.Safe.mono le_rfl (fun T w _ y J l => ?_) (TopL.safe o.top)
      have j := Nat.div_lt_of_lt_mul (show J < 2 ^ u.lb * 2 ^ u.f.gg by rwa [mul_comm, ← pow_add]); have i := Nat.mod_lt J (Nat.two_pow_pos u.lb)
      exact ⟨_, j, _, i, Nat.mod_mod_of_dvd _ p, (y _ j).1, (y _ j).2.1, by simpa only [Nat.div_add_mod] using (y _ j).2.2 _ i⟩
  refine ⟨by cases fp; exacts [TopL.run o.top (e1 ▸ tabs n1), TopL.runS (os rfl) (e1 ▸ tabs n1)], fun n L a => IOP.Safe.mono le_rfl (fun T w _ y s z m => ?_) sa, ?_⟩
  · obtain ⟨J, l, v, e⟩ := its_mem m; obtain ⟨a1, -, a3, a4, a5⟩ := of_decide_eq_true a
    replace l : J < n := l.trans_eq (one_mul n)
    have b : t.ns x / 2 = 2 ^ u.lb := by omega
    obtain ⟨jj, j, ii, i, ij, r1, r2, r3⟩ := y J (l.trans_le a1)
    have ps : ∀ I < 2 ^ (u.f.gg + u.lb) + 2 ^ u.la, prS dK0 w.1 I = pq (slL (2 ^ (u.f.gg + u.lb)) n L.toArray I) := fun I q => by rw [s, ← item_wds (f := slL _ n L.toArray) q, pq_item]; simp only [prS, dK0, toQ_fl']; rfl
    have := (cl RealB _ _ r2 r1).2.2 _ _ (b ▸ i) _ ?_ r3 <;> rw [ps _ (by omega), show slL _ n L.toArray J = z.2 by simp [slL, l, l.trans_le a1, e]] at *; swap
    · exact fun q => a5 (pq_inj (b := ⟨0, 0, 0, 0⟩) q ▸ List.mem_of_getElem? ((List.getElem?_take_of_lt l).trans e))
    change z.1 = t.la x _ at v
    refine ⟨(t.la x (J % 2), item (u.P.rdS sf (wd (u.cl T w jj) 0)) ii), ⟨v.symm, ?_⟩, .inr ⟨_, j, ⟨r2, fun c d e => (ite_self _).mpr (r1 c d e), rfl⟩, ii, show 2 * ii < t.ns x by omega, by rw [← ij, ← n3]; rfl⟩⟩
    rw [Lnk, ij, ← pq_item] at this
    rcases Nat.mod_two_eq_zero_or_one J with q | q <;> rw [q] at v this
    · obtain ⟨d, d1, d2⟩ := (if_neg zero_ne_one).mp this
      rw [ps _ (by omega)] at d2
      refine (if_pos v).mpr ⟨_, ?_, d2⟩
      rw [slL, if_neg (by omega), Nat.add_sub_cancel_left]
      by_cases f : n + d < L.length
      exacts [List.mem_of_getElem? (i := d) (by simp [f]), List.mem_of_getElem? (i := 0) (by simp [f, a3])]
    · exact (if_neg (v ▸ n4)).mpr (pq_inj this).symm
  · rintro B ⟨W, _⟩ - ⟨r, g, (rfl : _ = u.P.rdS sf (wd W 0))⟩
    obtain ⟨_, _, _, a1, a2, a3⟩ := (cl (fun g => if g.1.ct.d = LF then B g else RealB g) _ _ r g).2.1
    exact ⟨n2, _, 0, zx, _, _, _, a1, a2, e2 ▸ a3.slice fun g e => by rw [if_pos e]⟩
#print axioms lift_law
end SliceQuantum.TL
end TowerProofs
