import TowerProofs.LiftTopLink
import TowerProofs.SidesFormats
import TowerProofs.TowerAcceptance
import TowerProofs.UnionLaneProgram
/-! The top of the tower as one object: reference, tree, extractor, test. -/
set_option synthInstance.maxSize 4000
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier
open Fmt IndexMaps WeightExact
open TowerProofs.SlotProgramsModel.Rgs (dK0)
/-- f.cls 12 = 0; f.nU = 4 C + H + shift + 1; f.ns = 2 (2^(g + lb) + 2^la + 2^(g + lb)); po = first pad slot; p, v :: s = certificates of the levels -/
structure TopL where
  f : Fmt
  P : SlotProgramsModel.Prog
  (lb la po : ℕ)
  (p v : LvC)
  s : List LvC
namespace TopL
variable (t : TopL) (TB : T2 Q)
abbrev M := List TowerField.K
abbrev O := M × List (List Q) × (ℕ → Q)
def q (i : ℕ) : Lv := t.f.lv.getD i ⟨0, 0, 0, 0, 0, 0, 0⟩
def ref : List Ins := t.f.refML (t.f.padsT t.po) (t.P.cls.getD 12 0) t.lb t.la true
/-- the key of the columns comes first and stays in the output -/
noncomputable def V : IOP M (BlakeCipher.NF.Cell0 1024) M (M × O) := (IOP.send 74 fun ky => (VML (coin0 1024) dK0 (unK dK0 ky) t.f t.P TB (t.f.padsT t.po) t.lb t.la (t.q 0) (t.q 1) (t.f.lv.drop 2) t.p t.v t.s).bind fun o => .ret (ky, o)).bind
  fun o => .ret (o.2.1, o.1, o.2.2)
noncomputable def cl (T : List (Tab M)) (o : M × O) : ℕ → Rows.Client := let c := coin0 1024; let f := t.f; let N := c.core f.X dK0 (soY (shO f) ((kl f).sys t.P)) (f.LN + 10) (lvM c (unK dK0 o.2.1) f (t.q 0) t.p) []
  (kl f).cl (soW (shO f) (f.LN + 10) (N.bits (lo (ext T o.2.2.2 ((lvs c dK0 f 1 (t.q 1 :: f.lv.drop 2) (t.v :: t.s)).map (·.toLv)) N.L0 0 2 o.2.2.1))))
def Ok : Prop := t.f.lv = t.q 0 :: t.q 1 :: t.f.lv.drop 2 ∧ (∀ TB, GoodT t.f t.P TB (t.f.padsT t.po) 4 (t.q 0) (t.q 1) (t.f.lv.drop 2) t.p t.v t.s) ∧ GoodL t.f t.P.z12 t.lb t.la (t.q 0) ∧ t.f.nm = 0 ∧ t.f.np = 0
instance (f q u r p v s) : Decidable (BotM f q u r p v s) := by unfold BotM; infer_instance
/-- row i j = the slot of the row of the pads i, j (advice) -/
def okB (row : ℕ → ℕ → ℕ) : Bool := let f := t.f; let P := t.P.z12; let D := f.padsT t.po; let c := t.P.cls.getD 12 0; let lf := fun i => MaskedSides.leaf f P D.lw D.lp row i (i + 1)
  (sides f P).all id && decide (2 ≤ f.lv.length ∧ BotM f (t.q 0) (t.q 1) (f.lv.drop 2) t.p t.v t.s) && (List.range 4).all (fun l => lf (klp f l + 2 * (9 + f.NT + 13))) && (List.range (f.gg + 4)).all (fun j => lf (kpT f 4 j)) &&
  decide (f.pl = true ∧ f.nm = 0 ∧ f.np = 0 ∧ (lg (f.gg + nrT f 4) ≤ 64 ∧ c % 2 ^ 12 = 0 ∧ c ≤ t.P.cls.getD 11 0 ∧ c ≤ t.P.cls.getD 0 0) ∧
    f.ns = 2 * (2 ^ (f.gg + t.lb) + 2 ^ t.la + 2 ^ (f.gg + t.lb)) ∧ t.lb + 4 ≤ f.sp ∧ t.la ≤ 15 ∧ lg (f.gg + max f.sp 19) ≤ 64)
/-- the public words of every client: none but 1 -/
def pub (k : ℕ) (x : M) : ℕ → Q := pubV t.f (words dK0 t.f x) k
variable {t TB}
attribute [local irreducible] BotM sides padsT in
theorem ok_of {row} (hc : t.f.cls = (t.P.z12.cls.getD · 0)) (ht : t.f.ct = ctOf t.P.z12) (cb : t.f.CB = cbQ) (h : t.okB row = true) : t.Ok := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a, l, b⟩, c⟩, d⟩, e1, e2, e3, e4, e5⟩ := h
  simp only [List.all_eq_true, List.mem_range, MaskedSides.leaf, decide_eq_true_eq] at c d
  unfold BotM at b
  have g := fun TB => good0 TB a hc ht; have n := (g 0).num; have z : 12 ≤ t.f.sp := (g 0).fit.n.1
  exact ⟨by revert l; unfold q; rcases t.f.lv with _ | ⟨_, _ | _⟩ <;> simp, fun TB => ⟨b.1, b.2.1, ⟨cb, (g TB).ok⟩, ⟨by omega, n.1, n.2.2.1, n.2.2.2.2.2.1 e1, e4⟩, ⟨(g TB).fit, (g TB).up, (g TB).run, n.2.2.2.2.1, (g TB).len⟩,
    fun i m => have x := c i m; ⟨x.1, x.2.1, x.2.2.1, _, x.2.2.2⟩, fun i m => have x := d i m; ⟨x.1, x.2.1, x.2.2.1, _, x.2.2.2⟩⟩, ⟨⟨e1, n.2.2.2.2.2.2.1, b.2.2.1, b.2.2.2, n.2.2.2.2.2.2.2.1, e5⟩, (g 0).ct⟩, e2, e3⟩
variable (h : t.Ok)
include h
/-- the words of a client do not depend on the statement -/
theorem wd_pub (W k x) : SlotProgramsModel.wd W (t.pub k x) = SlotProgramsModel.wd W 0 := funext fun n => by
  unfold SlotProgramsModel.wd; dsimp only; split_ifs <;> first | rfl | (rw [pub, pubV, h.2.2.2.1, h.2.2.2.2, if_neg (by omega), if_neg (by omega)]; rfl)
/-- every client meets the rows on true calls, and its item i holds pair 2^lb k + i of the statement, the anchor words being read from the pairs after the list -/
theorem safe : (t.V TB).Safe (1 / 2 ^ (128 + t.f.X)) (fun T o => ∀ k < 2 ^ t.f.gg, let w := SlotProgramsModel.wd (t.cl T o k) 0
    (∀ c d, t.P.ct[SlotProgramsModel.ctq t.P.inb c]? = some d → (Rows.gate ((t.cl T o k).cal c) d).2 = Rows.E (Rows.gate ((t.cl T o k).cal c) d).1) ∧ t.P.Sat w ∧
    ∀ i < 2 ^ t.lb, KL.Item t.P t.la (fun a => prS dK0 o.1 (2 ^ (t.f.gg + t.lb) + a)) w i (prS dK0 o.1 (2 ^ t.lb * k + i))) [] :=
  (IOP.safe_bind _ _ _).mpr fun ky => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T o _ y k l => by
    have := y.2 k l; dsimp only at this; rw [show pubV t.f (words dK0 t.f o.1) k = t.pub k o.1 from rfl, wd_pub h] at this
    exact ⟨fun c d e => Rows.n4_sound _ _ (this.1.1 c d e), this.1.2, this.2⟩) (safeML dK0 _ (h.2.1 TB) h.2.2.1.num.2.2.2.2.2.2 (by show 4096 ≤ 1 + 4 * 1024; omega)))
theorem run {tv} (a : Tabs t.f t.P TB tv) (ρ x) : ∃ o, (cx0 1024 tv ρ x).Run (t.V TB) t.ref (x, o) :=
  have ⟨_, _, r⟩ := Cx.runML1 (C := cx0 1024 tv ρ x) (h.2.1 TB) h.2.2.1 ⟨a.n, a.p, a.ml⟩ h.1; ⟨_, Cx.Run.map _ _ r⟩
#print axioms ok_of
#print axioms safe
#print axioms run
end TopL
end TowerProofs.ReferenceVerifier
